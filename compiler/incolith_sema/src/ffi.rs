// Copyright (c) 2026 ma5a10
//
// This Source Code Form is subject to the terms of the Mozilla Public
// License, v. 2.0. If a copy of the MPL was not distributed with this
// file, You can obtain one at https://mozilla.org/MPL/2.0/.

//! Pass 2.5 & Pass 4b: C-FFI ABI/attribute validation, FFI-safe type checking (`E4002`),
//! `unsafe` boundary enforcement (`E4001`), callback capture rejection (`E4003`),
//! `#[repr(...)]` layout rules (`E4004`), and `CString` / `c"..."` safety (`E4005`).

use std::collections::HashSet;

use incolith_ast::{
    AssignOp, Attribute, AttributeInput, BinaryOp, BindingTarget, Block, ClassMember, Decl,
    DeclKind, ExportKind, Expr, ExprKind, ExternBlockDecl, ExternMember, ExternParameterList,
    LiteralKind, PrefixUnaryOp, Program, SingleExternDecl, SourceElement, Span, Stmt, StmtKind,
    StructDecl, StructMember, SwitchCase, Type, TypeKind,
};
use incolith_diag::{DiagnosticBag, FileId};

use crate::check_expr::unwrap_parens;
use crate::collect::CollectedModule;
use crate::diagnostic;
use crate::model::{ExternMeta, ModuleSema, Resolution, SemanticModel, StructRepr};
use crate::prelude::PreludeSymbols;
use crate::symbol::{ModuleId, SymbolId, SymbolKind, SymbolTable};
use crate::types::{PrimitiveTy, Ty, TyId, TypeInterner};

/// Maximum alignment accepted by `#[repr(align(N))]` (512 MiB, power of two).
const MAX_REPR_ALIGN: u32 = 536_870_912;

/// Classification of an AST declaration site for attribute placement validation (`E4004`).
#[derive(Debug, Clone, Copy, PartialEq, Eq)]
enum AttrTarget {
    Struct,
    ExternBlock,
    ExternFunction,
    ExternVariable,
    SingleExternImport,
    SingleExternExport { is_exported: bool },
    Other,
}

/// Extracted linkage attributes returned by [`validate_attributes`].
#[derive(Debug, Default)]
struct ParsedAttrs {
    link_libs: Vec<String>,
    link_name: Option<String>,
    export_name: Option<String>,
    repr: StructRepr,
}

/// Executes Pass 2.5 validation of attributes, `#[repr(...)]`, `extern` ABI/params, `VaList`,
/// and FFI-safe signatures across all declarations in `program`.
pub(crate) fn validate_module_decls(
    model: &mut SemanticModel,
    diagnostics: &mut DiagnosticBag,
    _module_id: ModuleId,
    file_id: FileId,
    program: &Program,
    collected: &CollectedModule,
) {
    let mut new_reprs: Vec<(SymbolId, StructRepr)> = Vec::new();
    let mut new_externs: Vec<(SymbolId, ExternMeta)> = Vec::new();

    // Stage 1: parse attributes, record `StructRepr` and `ExternMeta`, validate ABI & `VaList`.
    {
        let mut validator = DeclFfiValidator {
            diagnostics,
            file_id,
            collected,
            new_reprs: &mut new_reprs,
            new_externs: &mut new_externs,
        };
        validator.run(program);
    }

    for (sym, repr) in new_reprs {
        model.set_struct_repr(sym, repr);
    }
    for (sym, meta) in new_externs {
        model.set_extern_meta(sym, meta);
    }

    // Stage 2: run FFI-safe type checks now that all `#[repr(union)]` flags are recorded.
    let mut checker = SignatureFfiChecker {
        model,
        diagnostics,
        file_id,
        collected,
    };
    checker.run(program);
}

struct DeclFfiValidator<'a> {
    diagnostics: &'a mut DiagnosticBag,
    file_id: FileId,
    collected: &'a CollectedModule,
    new_reprs: &'a mut Vec<(SymbolId, StructRepr)>,
    new_externs: &'a mut Vec<(SymbolId, ExternMeta)>,
}

impl<'a> DeclFfiValidator<'a> {
    /// Walks every top-level element in `program` to validate attributes, `#[repr]`, and `extern` rules.
    fn run(&mut self, program: &Program) {
        for elem in &program.elements {
            match elem {
                SourceElement::Decl(d) => self.visit_decl(d, &[], false),
                SourceElement::Export(exp) => match &exp.kind {
                    ExportKind::Decl(d) => self.visit_decl(d, &exp.attributes, true),
                    ExportKind::Named { .. } | ExportKind::Default(_) => {}
                },
                SourceElement::Stmt(stmt) => self.visit_stmt(stmt),
                SourceElement::Import(_) => {}
            }
        }
    }

    /// Recursively walks statements to validate nested declarations and reject misplaced `VaList` annotations.
    fn visit_stmt(&mut self, stmt: &Stmt) {
        match &stmt.kind {
            StmtKind::Decl(d) => self.visit_decl(d, &[], false),
            StmtKind::Block(b) => self.visit_block(b),
            StmtKind::Unsafe(u) => self.visit_block(&u.block),
            StmtKind::If(i) => {
                self.visit_stmt(&i.then_branch);
                if let Some(el) = &i.else_branch {
                    self.visit_stmt(el);
                }
            }
            StmtKind::While(w) => self.visit_stmt(&w.body),
            StmtKind::DoWhile(dw) => self.visit_stmt(&dw.body),
            StmtKind::For(f) => match f.as_ref() {
                incolith_ast::ForStmt::Standard { init, body, .. } => {
                    if let Some(
                        incolith_ast::ForInit::Let(decls) | incolith_ast::ForInit::Const(decls),
                    ) = init
                    {
                        for vd in decls {
                            if let Some(ty) = &vd.ty {
                                self.check_no_va_list_in_type(ty);
                            }
                        }
                    }
                    self.visit_stmt(body);
                }
                incolith_ast::ForStmt::Iteration { body, .. } => {
                    self.visit_stmt(body);
                }
            },
            StmtKind::Switch(sw) => {
                for case in &sw.cases {
                    let body = match case {
                        SwitchCase::Case { body, .. } | SwitchCase::Default { body, .. } => body,
                    };
                    for s in body {
                        self.visit_stmt(s);
                    }
                }
            }
            StmtKind::Defer(d) => self.visit_stmt(&d.statement),
            StmtKind::Labeled(l) => self.visit_stmt(&l.statement),
            StmtKind::Variable(vs) => self.check_no_va_list_in_var_stmt(vs),
            StmtKind::Using(us) => {
                if let Some(ty) = &us.ty {
                    self.check_no_va_list_in_type(ty);
                }
            }
            StmtKind::Expr(_)
            | StmtKind::Return(_)
            | StmtKind::Break(_)
            | StmtKind::Continue(_)
            | StmtKind::Debugger
            | StmtKind::Empty
            | StmtKind::Error => {}
        }
    }

    /// Walks all statements inside a lexical block.
    fn visit_block(&mut self, block: &Block) {
        for stmt in &block.statements {
            self.visit_stmt(stmt);
        }
    }

    /// Dispatches a declaration node to its attribute, `#[repr]`, `extern`, and `VaList` checks.
    fn visit_decl(&mut self, decl: &Decl, extra_attrs: &[Attribute], is_exported: bool) {
        match &decl.kind {
            DeclKind::Struct(st) => {
                let attrs = merge_attrs(extra_attrs, &st.attributes);
                let parsed = self.validate_attributes(&attrs, AttrTarget::Struct);
                if let Some(&sym_id) = self.collected.decl_symbols.get(&decl.id) {
                    self.new_reprs.push((sym_id, parsed.repr));
                    if parsed.repr.is_union {
                        self.validate_union_struct(st);
                    }
                }
                for member in &st.members {
                    match member {
                        StructMember::Field(f) => {
                            if let Some(ty) = &f.ty {
                                self.check_no_va_list_in_type(ty);
                            }
                        }
                        StructMember::Constructor(c) => {
                            self.check_no_va_list_in_params(&c.params);
                            self.visit_block(&c.body);
                        }
                        StructMember::Method(m) => {
                            self.check_no_va_list_in_params(&m.params);
                            if let Some(ret) = &m.return_type {
                                self.check_no_va_list_in_return_type(ret);
                            }
                            self.visit_block(&m.body);
                        }
                    }
                }
            }
            DeclKind::ExternBlock(eb) => {
                let attrs = merge_attrs(extra_attrs, &eb.attributes);
                let parsed = self.validate_attributes(&attrs, AttrTarget::ExternBlock);
                self.validate_extern_block(eb, &parsed.link_libs, is_exported);
            }
            DeclKind::SingleExtern(se) => {
                let attrs = merge_attrs(extra_attrs, &se.attributes);
                let target = if se.body.is_some() {
                    AttrTarget::SingleExternExport { is_exported }
                } else {
                    AttrTarget::SingleExternImport
                };
                let parsed = self.validate_attributes(&attrs, target);
                self.validate_single_extern(decl.id, se, parsed, is_exported);
                if let Some(body) = &se.body {
                    self.visit_block(body);
                }
            }
            DeclKind::Function(f) => {
                let attrs = merge_attrs(extra_attrs, &f.attributes);
                self.validate_attributes(&attrs, AttrTarget::Other);
                self.check_no_va_list_in_params(&f.params);
                if let Some(ret) = &f.return_type {
                    self.check_no_va_list_in_return_type(ret);
                }
                if let Some(body) = &f.body {
                    self.visit_block(body);
                }
            }
            DeclKind::Class(c) => {
                let attrs = merge_attrs(extra_attrs, &c.attributes);
                self.validate_attributes(&attrs, AttrTarget::Other);
                for member in &c.members {
                    match member {
                        ClassMember::Field(f) => {
                            if let Some(ty) = &f.ty {
                                self.check_no_va_list_in_type(ty);
                            }
                        }
                        ClassMember::Constructor(ctor) => {
                            self.check_no_va_list_in_params(&ctor.params);
                            self.visit_block(&ctor.body);
                        }
                        ClassMember::Method(m) => {
                            self.check_no_va_list_in_params(&m.params);
                            if let Some(ret) = &m.return_type {
                                self.check_no_va_list_in_return_type(ret);
                            }
                            self.visit_block(&m.body);
                        }
                        ClassMember::GetterSetter(gs) => {
                            self.check_no_va_list_in_params(&gs.params);
                            if let Some(ty) = &gs.return_type {
                                self.check_no_va_list_in_type(ty);
                            }
                            self.visit_block(&gs.body);
                        }
                    }
                }
            }
            DeclKind::Enum(en) => {
                let attrs = merge_attrs(extra_attrs, &en.attributes);
                self.validate_attributes(&attrs, AttrTarget::Other);
            }
            DeclKind::TypeAlias(ta) => {
                let attrs = merge_attrs(extra_attrs, &ta.attributes);
                self.validate_attributes(&attrs, AttrTarget::Other);
                self.check_no_va_list_in_type(&ta.ty);
            }
            DeclKind::Interface(_) => {
                self.validate_attributes(extra_attrs, AttrTarget::Other);
            }
            DeclKind::Variable(vs) => {
                self.validate_attributes(extra_attrs, AttrTarget::Other);
                self.check_no_va_list_in_var_stmt(vs);
            }
            DeclKind::Using(us) => {
                self.validate_attributes(extra_attrs, AttrTarget::Other);
                if let Some(ty) = &us.ty {
                    self.check_no_va_list_in_type(ty);
                }
            }
            DeclKind::Error => {}
        }
    }

    /// Validates all attributes attached to `target`, emitting `E4004` on unknown/misplaced/malformed attributes.
    fn validate_attributes(&mut self, attrs: &[Attribute], target: AttrTarget) -> ParsedAttrs {
        let mut out = ParsedAttrs::default();
        let mut seen_packed = false;
        let mut seen_union = false;
        let mut seen_align = false;

        for attr in attrs {
            let name = attr.name.as_str();
            match name {
                "link" => {
                    if !matches!(
                        target,
                        AttrTarget::ExternBlock
                            | AttrTarget::ExternFunction
                            | AttrTarget::ExternVariable
                            | AttrTarget::SingleExternImport
                    ) {
                        self.diagnostics.push(diagnostic::invalid_extern_or_attribute(
                            self.file_id,
                            attr.span,
                            "`#[link(name = \"...\")]` can only be applied to external `extern` declarations",
                        ));
                        continue;
                    }
                    match &attr.input {
                        AttributeInput::Args(args) if args.len() == 1 => {
                            let arg = &args[0];
                            let key_ok = arg.name.as_ref().is_some_and(|n| n.as_str() == "name");
                            match (key_ok, extract_non_empty_string(&arg.value)) {
                                (true, Some(lib)) => out.link_libs.push(lib),
                                _ => {
                                    self.diagnostics
                                        .push(diagnostic::invalid_extern_or_attribute(
                                            self.file_id,
                                            attr.span,
                                            "`#[link(...)]` expects `name = \"<non-empty>\"`",
                                        ));
                                }
                            }
                        }
                        _ => {
                            self.diagnostics
                                .push(diagnostic::invalid_extern_or_attribute(
                                    self.file_id,
                                    attr.span,
                                    "`#[link(...)]` expects `name = \"<library>\"`",
                                ));
                        }
                    }
                }
                "link_name" => {
                    if !matches!(
                        target,
                        AttrTarget::ExternFunction
                            | AttrTarget::ExternVariable
                            | AttrTarget::SingleExternImport
                    ) {
                        self.diagnostics.push(diagnostic::invalid_extern_or_attribute(
                            self.file_id,
                            attr.span,
                            "`#[link_name = \"...\"]` can only be applied to bodyless `extern` functions or variables",
                        ));
                        continue;
                    }
                    match &attr.input {
                        AttributeInput::Value(expr) => {
                            if let Some(sym_name) = extract_non_empty_string(expr) {
                                out.link_name = Some(sym_name);
                            } else {
                                self.diagnostics
                                    .push(diagnostic::invalid_extern_or_attribute(
                                    self.file_id,
                                    attr.span,
                                    "`#[link_name = \"...\"]` requires a non-empty string literal",
                                ));
                            }
                        }
                        _ => {
                            self.diagnostics
                                .push(diagnostic::invalid_extern_or_attribute(
                                    self.file_id,
                                    attr.span,
                                    "`#[link_name = \"...\"]` requires a string value",
                                ));
                        }
                    }
                }
                "export_name" => {
                    if !matches!(target, AttrTarget::SingleExternExport { is_exported: true }) {
                        self.diagnostics.push(diagnostic::invalid_extern_or_attribute(
                            self.file_id,
                            attr.span,
                            "`#[export_name = \"...\"]` can only be applied to `export extern \"...\"` functions with a body",
                        ));
                        continue;
                    }
                    match &attr.input {
                        AttributeInput::Value(expr) => {
                            if let Some(sym_name) = extract_non_empty_string(expr) {
                                out.export_name = Some(sym_name);
                            } else {
                                self.diagnostics.push(diagnostic::invalid_extern_or_attribute(
                                    self.file_id,
                                    attr.span,
                                    "`#[export_name = \"...\"]` requires a non-empty string literal",
                                ));
                            }
                        }
                        _ => {
                            self.diagnostics
                                .push(diagnostic::invalid_extern_or_attribute(
                                    self.file_id,
                                    attr.span,
                                    "`#[export_name = \"...\"]` requires a string value",
                                ));
                        }
                    }
                }
                "repr" => {
                    if target != AttrTarget::Struct {
                        self.diagnostics
                            .push(diagnostic::invalid_extern_or_attribute(
                                self.file_id,
                                attr.span,
                                "`#[repr(...)]` can only be applied to `struct` declarations",
                            ));
                        continue;
                    }
                    let AttributeInput::Args(args) = &attr.input else {
                        self.diagnostics.push(diagnostic::invalid_extern_or_attribute(
                            self.file_id,
                            attr.span,
                            "`#[repr(...)]` expects one or more layout arguments (`C`, `packed`, `union`, `align(N)`)",
                        ));
                        continue;
                    };
                    if args.is_empty() {
                        self.diagnostics
                            .push(diagnostic::invalid_extern_or_attribute(
                                self.file_id,
                                attr.span,
                                "`#[repr(...)]` cannot be empty",
                            ));
                        continue;
                    }
                    for arg in args {
                        if arg.name.is_some() {
                            self.diagnostics
                                .push(diagnostic::invalid_extern_or_attribute(
                                    self.file_id,
                                    arg.span,
                                    "Unexpected named argument inside `#[repr(...)]`",
                                ));
                            continue;
                        }
                        match &arg.value.kind {
                            ExprKind::Ident(id) => match id.as_str() {
                                "C" => out.repr.is_c = true,
                                "packed" => {
                                    seen_packed = true;
                                    out.repr.is_packed = true;
                                }
                                "union" => {
                                    seen_union = true;
                                    out.repr.is_union = true;
                                }
                                other => {
                                    self.diagnostics
                                        .push(diagnostic::invalid_extern_or_attribute(
                                            self.file_id,
                                            id.span,
                                            format!("Unknown `#[repr(...)]` modifier `{}`", other),
                                        ));
                                }
                            },
                            ExprKind::Call {
                                callee,
                                args: call_args,
                                ..
                            } if matches!(&callee.kind, ExprKind::Ident(id) if id.as_str() == "align") =>
                            {
                                if call_args.len() != 1 {
                                    self.diagnostics
                                        .push(diagnostic::invalid_extern_or_attribute(
                                        self.file_id,
                                        arg.span,
                                        "`#[repr(align(N))]` expects exactly one integer argument",
                                    ));
                                    continue;
                                }
                                match &call_args[0].expr.kind {
                                    ExprKind::Literal(lit) => match &lit.kind {
                                        LiteralKind::Integer(int_lit) => {
                                            let n = int_lit.value;
                                            if n >= 1
                                                && n <= MAX_REPR_ALIGN as u64
                                                && n.is_power_of_two()
                                            {
                                                seen_align = true;
                                                out.repr.align = Some(n as u32);
                                            } else {
                                                self.diagnostics.push(
                                                    diagnostic::invalid_extern_or_attribute(
                                                        self.file_id,
                                                        call_args[0].expr.span,
                                                        "`#[repr(align(N))]` alignment must be a power of two in `1..=536870912`",
                                                    ),
                                                );
                                            }
                                        }
                                        _ => {
                                            self.diagnostics.push(
                                                diagnostic::invalid_extern_or_attribute(
                                                    self.file_id,
                                                    call_args[0].expr.span,
                                                    "`#[repr(align(N))]` requires a positive integer literal",
                                                ),
                                            );
                                        }
                                    },
                                    _ => {
                                        self.diagnostics.push(
                                            diagnostic::invalid_extern_or_attribute(
                                                self.file_id,
                                                call_args[0].expr.span,
                                                "`#[repr(align(N))]` requires a positive integer literal",
                                            ),
                                        );
                                    }
                                }
                            }
                            _ => {
                                self.diagnostics
                                    .push(diagnostic::invalid_extern_or_attribute(
                                        self.file_id,
                                        arg.span,
                                        "Invalid argument inside `#[repr(...)]`",
                                    ));
                            }
                        }
                    }
                }
                unknown => {
                    self.diagnostics
                        .push(diagnostic::invalid_extern_or_attribute(
                            self.file_id,
                            attr.span,
                            format!("Unknown attribute `#[{}]`", unknown),
                        ));
                }
            }
        }

        if seen_packed && seen_align {
            self.diagnostics
                .push(diagnostic::invalid_extern_or_attribute(
                    self.file_id,
                    attrs[0].span,
                    "`#[repr(packed)]` cannot be combined with `#[repr(align(N))]`",
                ));
        }
        if seen_union && seen_packed {
            self.diagnostics
                .push(diagnostic::invalid_extern_or_attribute(
                    self.file_id,
                    attrs[0].span,
                    "`#[repr(union)]` cannot be combined with `#[repr(packed)]`",
                ));
        }

        out
    }

    /// Validates `#[repr(union)]` structural restrictions (no generics, no constructors).
    fn validate_union_struct(&mut self, st: &StructDecl) {
        if let Some(tp) = &st.type_parameters {
            self.diagnostics
                .push(diagnostic::invalid_extern_or_attribute(
                    self.file_id,
                    tp.span,
                    format!(
                        "`#[repr(union)]` struct `{}` cannot have generic type parameters",
                        st.name.as_str()
                    ),
                ));
        }
        for member in &st.members {
            if let StructMember::Constructor(c) = member {
                self.diagnostics
                    .push(diagnostic::invalid_extern_or_attribute(
                        self.file_id,
                        c.span,
                        format!(
                            "`#[repr(union)]` struct `{}` cannot define a `constructor`",
                            st.name.as_str()
                        ),
                    ));
            }
        }
    }

    /// Validates an `extern "<ABI>" { ... }` block and its members.
    fn validate_extern_block(
        &mut self,
        eb: &ExternBlockDecl,
        block_libs: &[String],
        is_exported: bool,
    ) {
        self.validate_abi(&eb.abi.value, eb.abi.span);
        for member in &eb.members {
            match member {
                ExternMember::Function(ef) => {
                    let parsed =
                        self.validate_attributes(&ef.attributes, AttrTarget::ExternFunction);
                    let mut libs = block_libs.to_vec();
                    libs.extend(parsed.link_libs);
                    self.validate_extern_fn_params(
                        ef.name.as_str(),
                        ef.type_parameters.as_ref().map(|tp| tp.span),
                        &ef.params,
                        false,
                    );
                    if let Some(&sym_id) = self.collected.member_symbols.get(&ef.span) {
                        self.new_externs.push((
                            sym_id,
                            ExternMeta {
                                abi: eb.abi.value.clone(),
                                link_libs: libs,
                                link_name: parsed.link_name,
                                export_name: None,
                                has_body: false,
                                is_exported,
                                is_variadic: ef.params.is_variadic,
                                has_va_list: false,
                            },
                        ));
                    }
                }
                ExternMember::Variable(ev) => {
                    let parsed =
                        self.validate_attributes(&ev.attributes, AttrTarget::ExternVariable);
                    let mut libs = block_libs.to_vec();
                    libs.extend(parsed.link_libs);
                    self.check_no_va_list_in_type(&ev.ty);
                    if let Some(&sym_id) = self.collected.member_symbols.get(&ev.span) {
                        self.new_externs.push((
                            sym_id,
                            ExternMeta {
                                abi: eb.abi.value.clone(),
                                link_libs: libs,
                                link_name: parsed.link_name,
                                export_name: None,
                                has_body: false,
                                is_exported,
                                is_variadic: false,
                                has_va_list: false,
                            },
                        ));
                    }
                }
            }
        }
    }

    /// Validates a standalone `extern "<ABI>" function ...` declaration.
    fn validate_single_extern(
        &mut self,
        node_id: incolith_ast::NodeId,
        se: &SingleExternDecl,
        parsed: ParsedAttrs,
        is_exported: bool,
    ) {
        self.validate_abi(&se.abi.value, se.abi.span);
        let has_body = se.body.is_some();
        let has_va_list = self.validate_extern_fn_params(
            se.name.as_str(),
            se.type_parameters.as_ref().map(|tp| tp.span),
            &se.params,
            has_body,
        );
        if let Some(&sym_id) = self.collected.decl_symbols.get(&node_id) {
            self.new_externs.push((
                sym_id,
                ExternMeta {
                    abi: se.abi.value.clone(),
                    link_libs: parsed.link_libs,
                    link_name: parsed.link_name,
                    export_name: parsed.export_name,
                    has_body,
                    is_exported,
                    is_variadic: se.params.is_variadic,
                    has_va_list,
                },
            ));
        }
    }

    /// Checks that an `extern` calling convention string is one of `"C"`, `"stdcall"`, or `"system"`.
    fn validate_abi(&mut self, abi: &str, span: Span) {
        if !matches!(abi, "C" | "stdcall" | "system") {
            self.diagnostics.push(diagnostic::invalid_extern_or_attribute(
                self.file_id,
                span,
                format!(
                    "Unsupported `extern` ABI `\"{}\"` (expected `\"C\"`, `\"stdcall\"`, or `\"system\"`)",
                    abi
                ),
            ));
        }
    }

    /// Validates `extern` function parameters (no generics/defaults/`?`/invalid rest) and returns whether `...args: VaList` is used.
    fn validate_extern_fn_params(
        &mut self,
        name: &str,
        tp_span: Option<Span>,
        params: &ExternParameterList,
        has_body: bool,
    ) -> bool {
        if let Some(span) = tp_span {
            self.diagnostics
                .push(diagnostic::invalid_extern_or_attribute(
                    self.file_id,
                    span,
                    format!(
                        "`extern` function `{}` cannot declare generic type parameters",
                        name
                    ),
                ));
        }
        for param in &params.params {
            if param.default.is_some() {
                self.diagnostics
                    .push(diagnostic::invalid_extern_or_attribute(
                        self.file_id,
                        param.span,
                        format!(
                            "`extern` function `{}` cannot have default parameter values",
                            name
                        ),
                    ));
            }
            if param.is_optional {
                self.diagnostics
                    .push(diagnostic::invalid_extern_or_attribute(
                        self.file_id,
                        param.span,
                        format!(
                            "`extern` function `{}` cannot have `?` optional parameters",
                            name
                        ),
                    ));
            }
            if let Some(ty) = &param.ty {
                self.check_no_va_list_in_type(ty);
            }
        }
        if params.is_variadic {
            if has_body {
                self.diagnostics.push(diagnostic::invalid_extern_or_attribute(
                    self.file_id,
                    params.span,
                    "Use `...args: VaList` instead of C `...` when defining an `extern` function body",
                ));
            } else if params.params.is_empty() {
                self.diagnostics
                    .push(diagnostic::invalid_extern_or_attribute(
                    self.file_id,
                    params.span,
                    "Variadic `extern` function requires at least one fixed parameter before `...`",
                ));
            }
        }
        if let Some(rest) = &params.rest {
            let is_va_list = rest.ty.as_ref().is_some_and(is_va_list_type_ast);
            if !is_va_list {
                self.diagnostics
                    .push(diagnostic::invalid_extern_or_attribute(
                        self.file_id,
                        rest.span,
                        "Only `...args: VaList` rest parameters are allowed on `extern` functions",
                    ));
                return false;
            }
            if !has_body {
                self.diagnostics.push(diagnostic::invalid_extern_or_attribute(
                    self.file_id,
                    rest.span,
                    "`...args: VaList` can only be used on `extern` functions with a body; use `...` for external C imports",
                ));
            } else if params.params.is_empty() {
                self.diagnostics.push(diagnostic::invalid_extern_or_attribute(
                    self.file_id,
                    rest.span,
                    "`extern` function with `...args: VaList` requires at least one fixed parameter before it",
                ));
            }
            return has_body;
        }
        false
    }

    /// Rejects `VaList` annotations inside non-`extern` variable declarations.
    fn check_no_va_list_in_var_stmt(&mut self, vs: &incolith_ast::VariableStmt) {
        for vd in &vs.declarations {
            if let Some(ty) = &vd.ty {
                self.check_no_va_list_in_type(ty);
            }
        }
    }

    /// Rejects `VaList` annotations in standard callable parameter lists.
    fn check_no_va_list_in_params(&mut self, params: &incolith_ast::ParameterList) {
        for p in &params.params {
            if let Some(ty) = &p.ty {
                self.check_no_va_list_in_type(ty);
            }
        }
        if let Some(r) = &params.rest {
            if let Some(ty) = &r.ty {
                self.check_no_va_list_in_type(ty);
            }
        }
    }

    /// Rejects `VaList` annotations inside a function return-type clause.
    fn check_no_va_list_in_return_type(&mut self, ret: &incolith_ast::ReturnType) {
        if let incolith_ast::ReturnType::Type(ty) = ret {
            self.check_no_va_list_in_type(ty);
        }
    }

    /// Rejects `VaList` appearing in disallowed type annotation positions (`E4004`).
    fn check_no_va_list_in_type(&mut self, ty: &Type) {
        if is_va_list_type_ast(ty) {
            self.diagnostics.push(diagnostic::invalid_extern_or_attribute(
                self.file_id,
                ty.span,
                "`VaList` can only appear as the trailing `...args: VaList` parameter of an `extern` function with a body",
            ));
        }
    }
}

struct SignatureFfiChecker<'a> {
    model: &'a SemanticModel,
    diagnostics: &'a mut DiagnosticBag,
    file_id: FileId,
    collected: &'a CollectedModule,
}

impl<'a> SignatureFfiChecker<'a> {
    /// Checks FFI-safety of all `extern` signatures, `extern` globals, and `#[repr(union)]` fields.
    fn run(&mut self, program: &Program) {
        for elem in &program.elements {
            match elem {
                SourceElement::Decl(d) => self.visit_decl(d),
                SourceElement::Export(exp) => {
                    if let ExportKind::Decl(d) = &exp.kind {
                        self.visit_decl(d);
                    }
                }
                SourceElement::Stmt(Stmt {
                    kind: StmtKind::Decl(d),
                    ..
                }) => self.visit_decl(d),
                _ => {}
            }
        }
    }

    /// Checks a single declaration's FFI-safe types.
    fn visit_decl(&mut self, decl: &Decl) {
        match &decl.kind {
            DeclKind::Struct(st) => {
                if let Some(&sym_id) = self.collected.decl_symbols.get(&decl.id) {
                    if self.model.struct_repr(sym_id).is_some_and(|r| r.is_union) {
                        for member in &st.members {
                            if let StructMember::Field(f) = member {
                                if f.is_static {
                                    continue;
                                }
                                if let Some(&f_sym) = self.collected.member_symbols.get(&f.span) {
                                    if let Some(ty) = self.model.symbols.get(f_sym).ty {
                                        self.check_ffi_safe(ty, f.span, false, true);
                                    }
                                }
                            }
                        }
                    }
                }
            }
            DeclKind::ExternBlock(eb) => {
                for member in &eb.members {
                    match member {
                        ExternMember::Function(ef) => {
                            if let Some(&sym_id) = self.collected.member_symbols.get(&ef.span) {
                                self.check_extern_fn_signature(
                                    sym_id,
                                    ef.span,
                                    &ef.params,
                                    ef.return_type.as_ref(),
                                );
                            }
                        }
                        ExternMember::Variable(ev) => {
                            if let Some(&sym_id) = self.collected.member_symbols.get(&ev.span) {
                                if let Some(ty) = self.model.symbols.get(sym_id).ty {
                                    self.check_ffi_safe(ty, ev.ty.span, false, false);
                                }
                            }
                        }
                    }
                }
            }
            DeclKind::SingleExtern(se) => {
                if let Some(&sym_id) = self.collected.decl_symbols.get(&decl.id) {
                    self.check_extern_fn_signature(
                        sym_id,
                        se.span,
                        &se.params,
                        se.return_type.as_ref(),
                    );
                }
            }
            _ => {}
        }
    }

    /// Checks every parameter and return type of an `extern` function for FFI-safety (`E4002`).
    fn check_extern_fn_signature(
        &mut self,
        fn_sym: SymbolId,
        fn_span: Span,
        params: &ExternParameterList,
        ret_ast: Option<&Type>,
    ) {
        let Some(sig_ty) = self.model.symbols.get(fn_sym).ty else {
            return;
        };
        let Ty::Function(fn_ty) = self.model.types.get(sig_ty).clone() else {
            return;
        };
        for (idx, param) in fn_ty.params.iter().enumerate() {
            if param.is_rest && param.ty == self.model.prelude.va_list_ty {
                continue;
            }
            let p_span = params
                .params
                .get(idx)
                .and_then(|p| p.ty.as_ref().map(|t| t.span))
                .or_else(|| params.params.get(idx).map(|p| p.span))
                .unwrap_or(fn_span);
            self.check_ffi_safe(param.ty, p_span, false, false);
        }
        let ret_span = ret_ast.map_or(fn_span, |t| t.span);
        if !fn_ty.ret.is_dummy() {
            self.check_ffi_safe(fn_ty.ret, ret_span, true, false);
        }
    }

    /// Validates `ty` against FFI-safety rules and emits `E4002` with a targeted reason if unsafe.
    fn check_ffi_safe(
        &mut self,
        ty: TyId,
        span: Span,
        allow_void_never: bool,
        allow_fixed_array: bool,
    ) {
        if let Err(reason) = check_ffi_safe_ty(
            &self.model.types,
            &self.model.symbols,
            &self.model.prelude,
            ty,
            allow_void_never,
            allow_fixed_array,
            &mut HashSet::new(),
        ) {
            let name = self.model.types.format_ty(ty, &self.model.symbols);
            self.diagnostics
                .push(diagnostic::not_ffi_safe(self.file_id, span, &name, reason));
        }
    }
}

/// Checks whether `ty` is FFI-safe, returning a descriptive error reason on failure.
pub(crate) fn check_ffi_safe_ty(
    types: &TypeInterner,
    symbols: &SymbolTable,
    prelude: &PreludeSymbols,
    ty: TyId,
    allow_void_never: bool,
    allow_fixed_array: bool,
    visited: &mut HashSet<SymbolId>,
) -> Result<(), &'static str> {
    if ty.is_dummy() || types.is_error(ty) {
        return Ok(());
    }
    match types.get(ty) {
        Ty::Primitive(p) => match p {
            PrimitiveTy::I8
            | PrimitiveTy::I16
            | PrimitiveTy::I32
            | PrimitiveTy::I64
            | PrimitiveTy::Isize
            | PrimitiveTy::U8
            | PrimitiveTy::U16
            | PrimitiveTy::U32
            | PrimitiveTy::U64
            | PrimitiveTy::Usize
            | PrimitiveTy::F32
            | PrimitiveTy::F64
            | PrimitiveTy::Bool
            | PrimitiveTy::Rawptr => Ok(()),
            PrimitiveTy::Void | PrimitiveTy::Never if allow_void_never => Ok(()),
            PrimitiveTy::Void | PrimitiveTy::Never => {
                Err("`void` and `never` are only allowed in return position")
            }
            PrimitiveTy::Char => Err(
                "`char` enforces Unicode scalar invariants; use `c_char`, `ubyte`, or `uint` instead",
            ),
            PrimitiveTy::String => Err(
                "`string` is an ORC-managed heap object; use `*const ubyte` with `.toCString().asPtr()` instead",
            ),
        },
        Ty::Pointer { .. } => Ok(()),
        Ty::FixedArray { elem, .. } => {
            if !allow_fixed_array {
                return Err(
                    "fixed-length arrays `T[N]` are not allowed directly in `extern` signatures; pass `*T` / `*const T` with a length",
                );
            }
            check_ffi_safe_ty(types, symbols, prelude, *elem, false, true, visited)
        }
        Ty::Function(fn_ty) => {
            if fn_ty.type_param_count > 0 {
                return Err("generic function types cannot cross the C ABI");
            }
            for param in &fn_ty.params {
                if param.is_rest {
                    return Err("Incolith rest parameters cannot cross the C ABI");
                }
                check_ffi_safe_ty(
                    types,
                    symbols,
                    prelude,
                    param.ty,
                    false,
                    false,
                    visited,
                )?;
            }
            check_ffi_safe_ty(
                types,
                symbols,
                prelude,
                fn_ty.ret,
                true,
                false,
                visited,
            )
        }
        Ty::Named { symbol, type_args } => {
            // Null-Pointer-Optimized `Option<*T | *const T | rawptr | ffi_fn>`.
            if *symbol == prelude.option && type_args.len() == 1 {
                let inner = type_args[0];
                let is_npo = matches!(
                    types.get(inner),
                    Ty::Pointer { .. } | Ty::Primitive(PrimitiveTy::Rawptr)
                ) || (matches!(types.get(inner), Ty::Function(_))
                    && check_ffi_safe_ty(
                        types,
                        symbols,
                        prelude,
                        inner,
                        false,
                        false,
                        visited,
                    )
                    .is_ok());
                if is_npo {
                    return Ok(());
                }
                return Err(
                    "only `Option<*T>`, `Option<*const T>`, `Option<rawptr>`, and `Option<FFI fn>` are FFI-safe via null-pointer optimization",
                );
            }
            if *symbol == prelude.array || *symbol == prelude.readonly_array {
                return Err("dynamic arrays are ORC-managed; pass `*T` / `*const T` and `size_t`");
            }
            if *symbol == prelude.span || *symbol == prelude.readonly_span {
                return Err("`Span` / `ReadonlySpan` are second-class borrow views; pass `*T` / `*const T` and `size_t`");
            }
            if *symbol == prelude.map || *symbol == prelude.readonly_map {
                return Err("`Map` / `ReadonlyMap` are ORC-managed containers");
            }
            if *symbol == prelude.cstring {
                return Err("`CString` is an RAII wrapper; pass `.asPtr()` (`*const ubyte`) instead");
            }
            if *symbol == prelude.va_list {
                return Err("`VaList` can only be used as `...args: VaList` on an `extern` function definition");
            }
            match &symbols.get(*symbol).kind {
                SymbolKind::Class { .. } => {
                    Err("`class` types are ORC-managed; convert via `FFI.intoRaw(obj)` to `rawptr`")
                }
                SymbolKind::Interface { .. } => {
                    Err("`interface` fat pointers cannot cross the C ABI")
                }
                SymbolKind::Enum {
                    is_numeric_only, ..
                } => {
                    if *is_numeric_only {
                        Ok(())
                    } else {
                        Err("tagged payload `enum` types cannot cross the C ABI (except NPO `Option<ptr>`)")
                    }
                }
                SymbolKind::Struct { fields, .. } => {
                    if !visited.insert(*symbol) {
                        return Ok(());
                    }
                    let mut result = Ok(());
                    for &f_sym in fields {
                        let f_info = symbols.get(f_sym);
                        if !matches!(
                            f_info.kind,
                            SymbolKind::Field {
                                is_static: false,
                                ..
                            }
                        ) {
                            continue;
                        }
                        if let Some(f_ty) = f_info.ty {
                            if let Err(reason) = check_ffi_safe_ty(
                                types,
                                symbols,
                                prelude,
                                f_ty,
                                false,
                                true,
                                visited,
                            ) {
                                result = Err(reason);
                                break;
                            }
                        }
                    }
                    visited.remove(symbol);
                    result
                }
                _ => Err("type is not C-ABI compatible"),
            }
        }
        Ty::Reference { .. } => {
            Err("safe references `&T` cannot cross the C ABI; use raw pointers `*T` / `*const T`")
        }
        Ty::Tuple(_) => Err("tuple types have no guaranteed C-ABI layout; use a `struct`"),
        Ty::AnonymousStruct { .. } => {
            Err("anonymous struct types have no guaranteed C-ABI layout; use a named `struct`")
        }
        Ty::TypeParam { .. } | Ty::SelfType | Ty::IntLiteral(_) | Ty::TypeVar(_) => {
            Err("unresolved or generic type cannot cross the C ABI")
        }
        Ty::Error => Ok(()),
    }
}

/// Executes Pass 4b enforcement of `unsafe` boundaries (`E4001`), variadic/FFI-safe calls (`E4002`),
/// callback capture bans (`E4003`), `FFI.*<T>` ORC-type constraints (`E2009`), and `CString` safety (`E4005`).
pub(crate) fn check_module_bodies(
    model: &SemanticModel,
    diagnostics: &mut DiagnosticBag,
    module_id: ModuleId,
    file_id: FileId,
    program: &Program,
) {
    let Some(module) = model.module(module_id) else {
        return;
    };
    let mut checker = BodyFfiChecker {
        model,
        module,
        diagnostics,
        file_id,
        in_unsafe: false,
        cstring_ptr_locals: HashSet::new(),
    };
    checker.run(program);
}

struct BodyFfiChecker<'a> {
    model: &'a SemanticModel,
    module: &'a ModuleSema,
    diagnostics: &'a mut DiagnosticBag,
    file_id: FileId,
    in_unsafe: bool,
    /// Local variable symbols holding a pointer derived from a local `CString::asPtr()`.
    cstring_ptr_locals: HashSet<SymbolId>,
}

impl<'a> BodyFfiChecker<'a> {
    /// Checks all top-level statements, default exports, field initializers, and callable bodies.
    fn run(&mut self, program: &Program) {
        let mut saved_locals = HashSet::new();
        for elem in &program.elements {
            match elem {
                SourceElement::Decl(d) => self.visit_decl(d),
                SourceElement::Export(exp) => match &exp.kind {
                    ExportKind::Decl(d) => self.visit_decl(d),
                    ExportKind::Default(expr) => {
                        self.visit_expr(expr, false, false, false);
                    }
                    ExportKind::Named { .. } => {}
                },
                SourceElement::Stmt(stmt) => self.visit_stmt(stmt),
                SourceElement::Import(_) => {}
            }
        }
        std::mem::swap(&mut self.cstring_ptr_locals, &mut saved_locals);
    }

    /// Visits a declaration's initializers and callable bodies with isolated `CString` tracking per body.
    fn visit_decl(&mut self, decl: &Decl) {
        match &decl.kind {
            DeclKind::Function(f) => {
                if let Some(body) = &f.body {
                    self.visit_callable_body(body);
                }
            }
            DeclKind::SingleExtern(se) => {
                if let Some(body) = &se.body {
                    self.visit_callable_body(body);
                }
            }
            DeclKind::Struct(st) => {
                for member in &st.members {
                    match member {
                        StructMember::Field(f) => {
                            if let Some(init) = &f.init {
                                self.visit_expr(init, false, false, false);
                            }
                        }
                        StructMember::Constructor(c) => {
                            self.visit_callable_body(&c.body);
                        }
                        StructMember::Method(m) => {
                            self.visit_callable_body(&m.body);
                        }
                    }
                }
            }
            DeclKind::Class(c) => {
                for member in &c.members {
                    match member {
                        ClassMember::Field(f) => {
                            if let Some(init) = &f.init {
                                self.visit_expr(init, false, false, false);
                            }
                        }
                        ClassMember::Constructor(ctor) => {
                            self.visit_callable_body(&ctor.body);
                        }
                        ClassMember::Method(m) => {
                            self.visit_callable_body(&m.body);
                        }
                        ClassMember::GetterSetter(gs) => {
                            self.visit_callable_body(&gs.body);
                        }
                    }
                }
            }
            DeclKind::Variable(vs) => {
                for vd in &vs.declarations {
                    if let Some(init) = &vd.init {
                        self.check_var_init(vd, init);
                    }
                }
            }
            DeclKind::Using(us) => {
                self.visit_expr(&us.init, false, false, false);
            }
            DeclKind::Interface(_)
            | DeclKind::Enum(_)
            | DeclKind::TypeAlias(_)
            | DeclKind::ExternBlock(_)
            | DeclKind::Error => {}
        }
    }

    /// Visits a function/method/constructor body with fresh `unsafe` and `CString`-pointer tracking.
    fn visit_callable_body(&mut self, block: &Block) {
        let prev_unsafe = self.in_unsafe;
        let prev_locals = std::mem::take(&mut self.cstring_ptr_locals);
        self.in_unsafe = false;
        self.visit_block(block);
        self.in_unsafe = prev_unsafe;
        self.cstring_ptr_locals = prev_locals;
    }

    /// Visits all statements in a block.
    fn visit_block(&mut self, block: &Block) {
        for stmt in &block.statements {
            self.visit_stmt(stmt);
        }
    }

    /// Checks a single statement for `unsafe` rules and `CString` escape violations.
    fn visit_stmt(&mut self, stmt: &Stmt) {
        match &stmt.kind {
            StmtKind::Block(b) => self.visit_block(b),
            StmtKind::Unsafe(u) => {
                let prev = self.in_unsafe;
                self.in_unsafe = true;
                self.visit_block(&u.block);
                self.in_unsafe = prev;
            }
            StmtKind::Expr(e) => {
                // Expression statement is a safe host for a temporary `s.toCString().asPtr()`.
                self.visit_expr(e, true, false, false);
            }
            StmtKind::Variable(vs) => {
                for vd in &vs.declarations {
                    if let Some(init) = &vd.init {
                        self.check_var_init(vd, init);
                    }
                }
            }
            StmtKind::Using(us) => {
                self.visit_expr(&us.init, false, false, false);
                if self.is_temp_cstring_as_ptr(&us.init) {
                    self.diagnostics.push(diagnostic::cstring_safety_violation(
                        self.file_id,
                        us.init.span,
                        "Temporary `CString.asPtr()` cannot be stored in a variable; bind the `CString` to a local variable first",
                    ));
                }
            }
            StmtKind::Return(r) => {
                if let Some(expr) = &r.value {
                    self.visit_expr(expr, false, false, false);
                    if self.is_temp_cstring_as_ptr(expr) {
                        self.diagnostics.push(diagnostic::cstring_safety_violation(
                            self.file_id,
                            expr.span,
                            "Cannot return pointer from a temporary `CString.asPtr()`",
                        ));
                    } else if self.is_local_cstring_derived_ptr(expr) {
                        self.diagnostics.push(diagnostic::cstring_safety_violation(
                            self.file_id,
                            expr.span,
                            "Cannot return pointer derived from a local `CString` because it is freed at scope exit",
                        ));
                    }
                }
            }
            StmtKind::If(i) => {
                self.visit_expr(&i.condition, false, false, false);
                self.visit_stmt(&i.then_branch);
                if let Some(el) = &i.else_branch {
                    self.visit_stmt(el);
                }
            }
            StmtKind::While(w) => {
                self.visit_expr(&w.condition, false, false, false);
                self.visit_stmt(&w.body);
            }
            StmtKind::DoWhile(dw) => {
                self.visit_stmt(&dw.body);
                self.visit_expr(&dw.condition, false, false, false);
            }
            StmtKind::For(f) => match f.as_ref() {
                incolith_ast::ForStmt::Standard {
                    init,
                    test,
                    update,
                    body,
                } => {
                    if let Some(init) = init {
                        match init {
                            incolith_ast::ForInit::Let(decls)
                            | incolith_ast::ForInit::Const(decls) => {
                                for vd in decls {
                                    if let Some(e) = &vd.init {
                                        self.check_var_init(vd, e);
                                    }
                                }
                            }
                            incolith_ast::ForInit::Expr(exprs) => {
                                for e in exprs {
                                    self.visit_expr(e, true, false, false);
                                }
                            }
                        }
                    }
                    if let Some(cond) = test {
                        self.visit_expr(cond, false, false, false);
                    }
                    if let Some(updates) = update {
                        for e in updates {
                            self.visit_expr(e, true, false, false);
                        }
                    }
                    self.visit_stmt(body);
                }
                incolith_ast::ForStmt::Iteration { iterable, body, .. } => {
                    self.visit_expr(iterable, false, false, false);
                    self.visit_stmt(body);
                }
            },
            StmtKind::Switch(sw) => {
                self.visit_expr(&sw.target, false, false, false);
                for case in &sw.cases {
                    match case {
                        SwitchCase::Case { guard, body, .. } => {
                            if let Some(g) = guard {
                                self.visit_expr(g, false, false, false);
                            }
                            for s in body {
                                self.visit_stmt(s);
                            }
                        }
                        SwitchCase::Default { body, .. } => {
                            for s in body {
                                self.visit_stmt(s);
                            }
                        }
                    }
                }
            }
            StmtKind::Defer(d) => self.visit_stmt(&d.statement),
            StmtKind::Labeled(l) => self.visit_stmt(&l.statement),
            StmtKind::Decl(d) => self.visit_decl(d),
            StmtKind::Break(_)
            | StmtKind::Continue(_)
            | StmtKind::Debugger
            | StmtKind::Empty
            | StmtKind::Error => {}
        }
    }

    /// Validates a variable initializer against `CString` escape and tracks local `CString`-derived pointers.
    fn check_var_init(&mut self, vd: &incolith_ast::VariableDecl, init: &Expr) {
        self.visit_expr(init, false, false, false);
        if self.is_temp_cstring_as_ptr(init) {
            self.diagnostics.push(diagnostic::cstring_safety_violation(
                self.file_id,
                init.span,
                "Temporary `CString.asPtr()` cannot be stored in a variable; bind `let cs = s.toCString()` first",
            ));
            return;
        }
        if self.is_local_cstring_derived_ptr(init) {
            if let BindingTarget::Ident(id) = &vd.target {
                if let Some(sym_id) = self.module.span_symbol(id.span) {
                    let is_global = matches!(
                        self.model.symbols.get(sym_id).kind,
                        SymbolKind::Variable {
                            is_global: true,
                            ..
                        }
                    );
                    if is_global {
                        self.diagnostics.push(diagnostic::cstring_safety_violation(
                            self.file_id,
                            init.span,
                            "Pointer derived from local `CString` cannot escape into a global variable",
                        ));
                    } else {
                        self.cstring_ptr_locals.insert(sym_id);
                    }
                }
            }
        }
    }

    /// Checks an expression for `unsafe` requirements, callback/FFI-safe rules, and `CString`/`c"..."` safety.
    ///
    /// `allow_temp_cstring_ptr` is `true` only for expression statements and direct call arguments.
    /// `is_direct_assign_lhs` is `true` only for the direct LHS of `=` (so writing a union field stays Safe).
    /// `allow_captured_fn_ref` is unused here; captured callbacks are rejected at `extern` call sites.
    fn visit_expr(
        &mut self,
        expr: &Expr,
        allow_temp_cstring_ptr: bool,
        is_direct_assign_lhs: bool,
        _allow_captured_fn_ref: bool,
    ) {
        match &expr.kind {
            ExprKind::Literal(lit) => {
                if let LiteralKind::CString(cstr) = &lit.kind {
                    if cstr.value.contains('\0') {
                        self.diagnostics.push(diagnostic::cstring_safety_violation(
                            self.file_id,
                            expr.span,
                            "C string literal `c\"...\"` cannot contain an interior NUL byte (`\\0`)",
                        ));
                    }
                }
            }
            ExprKind::Ident(_) => {
                if let Some(Resolution::Symbol(sym_id)) = self.module.resolution(expr.id) {
                    if matches!(
                        self.model.symbols.get(sym_id).kind,
                        SymbolKind::ExternVar { .. }
                    ) && !self.in_unsafe
                    {
                        let name = &self.model.symbols.get(sym_id).name;
                        self.diagnostics.push(diagnostic::unsafe_required(
                            self.file_id,
                            expr.span,
                            &format!("Access to external variable `{}`", name),
                        ));
                    }
                }
            }
            ExprKind::Parenthesized(inner) => {
                self.visit_expr(inner, allow_temp_cstring_ptr, is_direct_assign_lhs, false);
            }
            ExprKind::Cast { expr: inner, .. } => {
                self.visit_expr(inner, allow_temp_cstring_ptr, false, false);
            }
            ExprKind::TypeTest { expr: inner, .. } => {
                self.visit_expr(inner, false, false, false);
            }
            ExprKind::Unsafe(block) => {
                let prev = self.in_unsafe;
                self.in_unsafe = true;
                self.visit_block(block);
                self.in_unsafe = prev;
            }
            ExprKind::UnaryPrefix { op, target } => {
                match op {
                    PrefixUnaryOp::Deref => {
                        if self.is_raw_pointer_expr(target) && !self.in_unsafe {
                            self.diagnostics.push(diagnostic::unsafe_required(
                                self.file_id,
                                expr.span,
                                "Dereferencing a raw pointer",
                            ));
                        }
                        self.visit_expr(target, false, false, false);
                    }
                    PrefixUnaryOp::PreInc | PrefixUnaryOp::PreDec => {
                        // Increment/decrement reads and writes the union field, so it requires `unsafe`.
                        self.visit_expr(target, false, false, false);
                    }
                    _ => self.visit_expr(target, false, false, false),
                }
            }
            ExprKind::UnaryPostfix { op, target } => {
                let _ = op;
                self.visit_expr(target, false, false, false);
            }
            ExprKind::Binary { op, left, right } => {
                if matches!(op, BinaryOp::Add | BinaryOp::Sub)
                    && (self.is_raw_pointer_expr(left) || self.is_raw_pointer_expr(right))
                    && !self.in_unsafe
                {
                    self.diagnostics.push(diagnostic::unsafe_required(
                        self.file_id,
                        expr.span,
                        "Raw pointer arithmetic",
                    ));
                }
                self.visit_expr(left, false, false, false);
                self.visit_expr(right, false, false, false);
            }
            ExprKind::Assign { op, target, value } => {
                let is_plain = *op == AssignOp::Assign;
                if matches!(op, AssignOp::AddAssign | AssignOp::SubAssign)
                    && self.is_raw_pointer_expr(target)
                    && !self.in_unsafe
                {
                    self.diagnostics.push(diagnostic::unsafe_required(
                        self.file_id,
                        expr.span,
                        "Raw pointer arithmetic",
                    ));
                }
                self.visit_expr(target, false, is_plain, false);
                self.visit_expr(value, false, false, false);

                if is_plain {
                    if self.is_temp_cstring_as_ptr(value) {
                        self.diagnostics.push(diagnostic::cstring_safety_violation(
                            self.file_id,
                            value.span,
                            "Temporary `CString.asPtr()` cannot be assigned and retained",
                        ));
                    } else if self.is_local_cstring_derived_ptr(value) {
                        let target_inner = unwrap_parens(target);
                        match &target_inner.kind {
                            ExprKind::Ident(_) => {
                                if let Some(Resolution::Symbol(sym_id)) =
                                    self.module.resolution(target_inner.id)
                                {
                                    let is_global = matches!(
                                        self.model.symbols.get(sym_id).kind,
                                        SymbolKind::Variable {
                                            is_global: true,
                                            ..
                                        }
                                    );
                                    if is_global {
                                        self.diagnostics.push(
                                            diagnostic::cstring_safety_violation(
                                                self.file_id,
                                                value.span,
                                                "Pointer derived from local `CString` cannot escape into a global variable",
                                            ),
                                        );
                                    } else {
                                        self.cstring_ptr_locals.insert(sym_id);
                                    }
                                }
                            }
                            ExprKind::Member { .. } | ExprKind::Index { .. } => {
                                self.diagnostics.push(diagnostic::cstring_safety_violation(
                                    self.file_id,
                                    value.span,
                                    "Pointer derived from local `CString` cannot escape into a field or collection",
                                ));
                            }
                            _ => {}
                        }
                    }
                }
            }
            ExprKind::Member { target, .. } => {
                // Reading a `#[repr(union)]` field requires `unsafe`; direct plain assignment LHS is Safe.
                if !is_direct_assign_lhs && !self.in_unsafe {
                    if let Some(Resolution::Member(sym_id)) = self.module.resolution(expr.id) {
                        if let SymbolKind::Field { owner, .. } = self.model.symbols.get(sym_id).kind
                        {
                            if self.model.struct_repr(owner).is_some_and(|r| r.is_union) {
                                let name = &self.model.symbols.get(sym_id).name;
                                self.diagnostics.push(diagnostic::unsafe_required(
                                    self.file_id,
                                    expr.span,
                                    &format!(
                                        "Reading field `{}` of a `#[repr(union)]` struct",
                                        name
                                    ),
                                ));
                            }
                        }
                    }
                }
                if !allow_temp_cstring_ptr && self.is_temp_cstring_as_ptr(expr) {
                    self.diagnostics.push(diagnostic::cstring_safety_violation(
                        self.file_id,
                        expr.span,
                        "Temporary `CString.asPtr()` only lives until the end of the enclosing statement; bind the `CString` first",
                    ));
                }
                self.visit_expr(target, false, false, false);
            }
            ExprKind::Index { target, index, .. } => {
                if self.is_raw_pointer_expr(target) && !self.in_unsafe {
                    self.diagnostics.push(diagnostic::unsafe_required(
                        self.file_id,
                        expr.span,
                        "Indexing a raw pointer",
                    ));
                }
                self.visit_expr(target, false, false, false);
                self.visit_expr(index, false, false, false);
            }
            ExprKind::Call { callee, args, .. } => {
                if !allow_temp_cstring_ptr && self.is_temp_cstring_as_ptr(expr) {
                    self.diagnostics.push(diagnostic::cstring_safety_violation(
                        self.file_id,
                        expr.span,
                        "Temporary `CString.asPtr()` can only be passed directly to a call or used in an expression statement",
                    ));
                }
                self.check_call_ffi(expr, callee, args);
            }
            ExprKind::New { callee, args, .. } => {
                self.visit_expr(callee, false, false, false);
                if let Some(list) = args {
                    for arg in list {
                        self.visit_expr(&arg.expr, true, false, false);
                    }
                }
            }
            ExprKind::ArrowFunction(arrow) => {
                // Nested arrow function starts a Safe context (does not inherit enclosing `unsafe`).
                let prev_unsafe = self.in_unsafe;
                let prev_locals = std::mem::take(&mut self.cstring_ptr_locals);
                self.in_unsafe = false;
                match &arrow.body {
                    incolith_ast::ArrowBody::Block(b) => self.visit_block(b),
                    incolith_ast::ArrowBody::Expr(e) => self.visit_expr(e, false, false, false),
                }
                self.in_unsafe = prev_unsafe;
                self.cstring_ptr_locals = prev_locals;
            }
            ExprKind::Ternary {
                condition,
                then_expr,
                else_expr,
            } => {
                self.visit_expr(condition, false, false, false);
                self.visit_expr(then_expr, allow_temp_cstring_ptr, false, false);
                self.visit_expr(else_expr, allow_temp_cstring_ptr, false, false);
            }
            ExprKind::Sequence(es) => {
                for (i, e) in es.iter().enumerate() {
                    let is_last = i + 1 == es.len();
                    self.visit_expr(e, is_last && allow_temp_cstring_ptr, false, false);
                }
            }
            ExprKind::Array(els) => {
                for el in els {
                    self.visit_expr(&el.expr, false, false, false);
                    if self.is_local_cstring_derived_ptr(&el.expr) {
                        self.diagnostics.push(diagnostic::cstring_safety_violation(
                            self.file_id,
                            el.expr.span,
                            "Pointer derived from local `CString` cannot escape into an array",
                        ));
                    }
                }
            }
            ExprKind::Object(members) => {
                for m in members {
                    match m {
                        incolith_ast::ObjectMember::Property { value, .. } => {
                            self.visit_expr(value, false, false, false);
                            if self.is_local_cstring_derived_ptr(value) {
                                self.diagnostics.push(diagnostic::cstring_safety_violation(
                                    self.file_id,
                                    value.span,
                                    "Pointer derived from local `CString` cannot escape into an object or map",
                                ));
                            }
                        }
                        incolith_ast::ObjectMember::Spread { expr: e, .. } => {
                            self.visit_expr(e, false, false, false);
                        }
                        incolith_ast::ObjectMember::Method(meth) => {
                            self.visit_callable_body(&meth.body);
                        }
                        incolith_ast::ObjectMember::Shorthand { .. } => {}
                    }
                }
            }
            ExprKind::StructInstantiation(si) => {
                for f in &si.fields {
                    match f {
                        incolith_ast::StructFieldInit::Field { value: Some(v), .. } => {
                            self.visit_expr(v, false, false, false);
                            if self.is_local_cstring_derived_ptr(v) {
                                self.diagnostics.push(diagnostic::cstring_safety_violation(
                                    self.file_id,
                                    v.span,
                                    "Pointer derived from local `CString` cannot escape into a struct field",
                                ));
                            }
                        }
                        incolith_ast::StructFieldInit::Spread { expr: e, .. } => {
                            self.visit_expr(e, false, false, false);
                        }
                        _ => {}
                    }
                }
            }
            ExprKind::Switch { target, arms } => {
                self.visit_expr(target, false, false, false);
                for arm in arms {
                    match arm {
                        incolith_ast::SwitchExprArm::Case { guard, body, .. } => {
                            if let Some(g) = guard {
                                self.visit_expr(g, false, false, false);
                            }
                            self.visit_expr(body, allow_temp_cstring_ptr, false, false);
                        }
                        incolith_ast::SwitchExprArm::Default { body, .. } => {
                            self.visit_expr(body, allow_temp_cstring_ptr, false, false);
                        }
                    }
                }
            }
            ExprKind::TemplateString(parts) => {
                for p in parts {
                    if let incolith_ast::TemplateStringPart::Expr(e) = p {
                        self.visit_expr(e, false, false, false);
                    }
                }
            }
            ExprKind::This
            | ExprKind::Super
            | ExprKind::Sizeof(_)
            | ExprKind::PredefinedTypeMember { .. }
            | ExprKind::Error => {}
        }
    }

    /// Validates `unsafe`, FFI-safe variadic/`VaList`, `FFI.*<T>` ORC bounds, and callback captures for a call.
    fn check_call_ffi(&mut self, call_expr: &Expr, callee: &Expr, args: &[incolith_ast::Argument]) {
        let p = &self.model.prelude;
        let callee_inner = unwrap_parens(callee);
        let callee_res = self.module.resolution(callee_inner.id);

        if let Some(res) = callee_res {
            match res {
                Resolution::Symbol(fn_sym) => {
                    if let Some(meta) = self.model.extern_meta(fn_sym) {
                        if (!meta.has_body || meta.has_va_list) && !self.in_unsafe {
                            let name = &self.model.symbols.get(fn_sym).name;
                            let msg = if meta.has_va_list {
                                format!("Calling variadic `export extern` function `{}`", name)
                            } else {
                                format!("Calling external `extern` function `{}`", name)
                            };
                            self.diagnostics.push(diagnostic::unsafe_required(
                                self.file_id,
                                call_expr.span,
                                &msg,
                            ));
                        }
                        self.check_extern_call_args(fn_sym, meta, args);
                    }
                }
                Resolution::Member(member_sym) => {
                    if member_sym == p.string_from_cstring && !self.in_unsafe {
                        self.diagnostics.push(diagnostic::unsafe_required(
                            self.file_id,
                            call_expr.span,
                            "Calling `string.fromCString`",
                        ));
                    } else if member_sym == p.va_list_next {
                        if !self.in_unsafe {
                            self.diagnostics.push(diagnostic::unsafe_required(
                                self.file_id,
                                call_expr.span,
                                "Calling `VaList.next<T>()`",
                            ));
                        }
                        if let Some(targs) = self.module.generic_instantiation(call_expr.id) {
                            if let Some(&t_ty) = targs.first() {
                                if let Err(reason) = check_ffi_safe_ty(
                                    &self.model.types,
                                    &self.model.symbols,
                                    &self.model.prelude,
                                    t_ty,
                                    false,
                                    false,
                                    &mut HashSet::new(),
                                ) {
                                    let name =
                                        self.model.types.format_ty(t_ty, &self.model.symbols);
                                    self.diagnostics.push(diagnostic::not_ffi_safe(
                                        self.file_id,
                                        call_expr.span,
                                        &name,
                                        reason,
                                    ));
                                }
                            }
                        }
                    } else if member_sym == p.ffi_borrow_raw || member_sym == p.ffi_from_raw {
                        if !self.in_unsafe {
                            let label = if member_sym == p.ffi_borrow_raw {
                                "Calling `FFI.borrowRaw<T>()`"
                            } else {
                                "Calling `FFI.fromRaw<T>()`"
                            };
                            self.diagnostics.push(diagnostic::unsafe_required(
                                self.file_id,
                                call_expr.span,
                                label,
                            ));
                        }
                        self.check_ffi_raw_type_arg(call_expr, member_sym);
                    } else if member_sym == p.ffi_into_raw {
                        self.check_ffi_raw_type_arg(call_expr, member_sym);
                    }
                }
                _ => {}
            }
        }

        // Visit callee and arguments (arguments are safe hosts for temporary `s.toCString().asPtr()`).
        self.visit_expr(callee, false, false, false);
        for arg in args {
            self.visit_expr(&arg.expr, true, false, false);
        }
    }

    /// Checks `FFI.intoRaw<T>` / `borrowRaw<T>` / `fromRaw<T>` type argument `T` is an ORC-managed heap type (`E2009`).
    fn check_ffi_raw_type_arg(&mut self, call_expr: &Expr, method_sym: SymbolId) {
        let Some(targs) = self.module.generic_instantiation(call_expr.id) else {
            return;
        };
        let Some(&t_ty) = targs.first() else {
            return;
        };
        if t_ty.is_dummy() || self.model.types.is_error(t_ty) {
            return;
        }
        let is_orc_heap = match self.model.types.get(t_ty) {
            Ty::Primitive(PrimitiveTy::String) => true,
            Ty::Named { symbol, .. } => matches!(
                self.model.symbols.get(*symbol).kind,
                SymbolKind::Class { .. }
            ),
            Ty::TypeParam { .. } | Ty::TypeVar(_) => true,
            _ => false,
        };
        if !is_orc_heap {
            let method_name = &self.model.symbols.get(method_sym).name;
            let ty_str = self.model.types.format_ty(t_ty, &self.model.symbols);
            self.diagnostics.push(diagnostic::generic_argument_error(
                self.file_id,
                call_expr.span,
                format!(
                    "`FFI.{}<T>` requires an ORC-managed heap type (`class`, `Object`, `Array`, `Map`, or `string`), found `{}`",
                    method_name, ty_str
                ),
            ));
        }
    }

    /// Checks variadic FFI-safety (`E4002`) and non-capturing callback constraints (`E4003`) for an `extern` call.
    fn check_extern_call_args(
        &mut self,
        fn_sym: SymbolId,
        meta: &ExternMeta,
        args: &[incolith_ast::Argument],
    ) {
        let Some(sig_ty) = self.model.symbols.get(fn_sym).ty else {
            return;
        };
        let Ty::Function(fn_ty) = self.model.types.get(sig_ty).clone() else {
            return;
        };
        let fixed_count = if meta.has_va_list {
            fn_ty.params.len().saturating_sub(1)
        } else {
            fn_ty.params.len()
        };

        for (idx, arg) in args.iter().enumerate() {
            if idx < fixed_count {
                let param_ty = fn_ty.params[idx].ty;
                let expects_fn_ptr = matches!(self.model.types.get(param_ty), Ty::Function(_))
                    || self
                        .model
                        .prelude
                        .as_option(&self.model.types, param_ty)
                        .is_some_and(|inner| {
                            matches!(self.model.types.get(inner), Ty::Function(_))
                        });
                if expects_fn_ptr {
                    self.check_callback_arg_non_capturing(&arg.expr);
                }
            } else if meta.is_variadic || meta.has_va_list {
                if let Some(arg_ty) = self.module.node_type(arg.expr.id) {
                    if let Err(reason) = check_ffi_safe_ty(
                        &self.model.types,
                        &self.model.symbols,
                        &self.model.prelude,
                        arg_ty,
                        false,
                        false,
                        &mut HashSet::new(),
                    ) {
                        let ty_str = self.model.types.format_ty(arg_ty, &self.model.symbols);
                        self.diagnostics.push(diagnostic::not_ffi_safe(
                            self.file_id,
                            arg.expr.span,
                            &ty_str,
                            reason,
                        ));
                    }
                    if matches!(self.model.types.get(arg_ty), Ty::Function(_)) {
                        self.check_callback_arg_non_capturing(&arg.expr);
                    }
                }
            }
        }
    }

    /// Rejects capturing arrow functions or instance method values passed to a C callback parameter (`E4003`).
    fn check_callback_arg_non_capturing(&mut self, arg_expr: &Expr) {
        let inner = unwrap_parens(arg_expr);
        match &inner.kind {
            ExprKind::ArrowFunction(_) => {
                let captures = self.module.closure_captures(inner.id).unwrap_or(&[]);
                if !captures.is_empty() {
                    self.diagnostics.push(diagnostic::closure_in_ffi_callback(
                        self.file_id,
                        arg_expr.span,
                        "Capturing closure cannot be converted to a C function pointer",
                    ));
                }
            }
            ExprKind::Member { .. } => {
                if let Some(Resolution::Member(m_sym)) = self.module.resolution(inner.id) {
                    if let SymbolKind::Method {
                        is_static: false, ..
                    } = self.model.symbols.get(m_sym).kind
                    {
                        self.diagnostics.push(diagnostic::closure_in_ffi_callback(
                            self.file_id,
                            arg_expr.span,
                            "Instance method reference captures `this` and cannot be passed as a C function pointer",
                        ));
                    }
                }
            }
            ExprKind::Ident(_) => {
                if let Some(Resolution::Symbol(sym_id)) = self.module.resolution(inner.id) {
                    if matches!(
                        self.model.symbols.get(sym_id).kind,
                        SymbolKind::Variable { .. }
                    ) {
                        // A local variable of function type is a fat closure pointer in general.
                        self.diagnostics.push(diagnostic::closure_in_ffi_callback(
                            self.file_id,
                            arg_expr.span,
                            "Function-typed variable may carry a closure environment and cannot be passed as a C function pointer",
                        ));
                    }
                }
            }
            _ => {}
        }
    }

    /// Returns `true` if `expr` has a concrete raw pointer type (`*T` or `*const T`).
    fn is_raw_pointer_expr(&self, expr: &Expr) -> bool {
        self.module
            .node_type(expr.id)
            .is_some_and(|ty| matches!(self.model.types.get(ty), Ty::Pointer { .. }))
    }

    /// Returns `true` if `expr` (ignoring parens/casts) is an immediate `.asPtr()` call on a temporary `CString`.
    fn is_temp_cstring_as_ptr(&self, expr: &Expr) -> bool {
        let mut cur = expr;
        while let ExprKind::Parenthesized(inner) | ExprKind::Cast { expr: inner, .. } = &cur.kind {
            cur = inner;
        }
        let ExprKind::Call { callee, .. } = &cur.kind else {
            return false;
        };
        let callee_inner = unwrap_parens(callee);
        if self.module.resolution(callee_inner.id)
            != Some(Resolution::Member(self.model.prelude.cstring_as_ptr))
        {
            return false;
        }
        let ExprKind::Member { target, .. } = &callee_inner.kind else {
            return false;
        };
        let recv = unwrap_parens(target);
        !matches!(recv.kind, ExprKind::Ident(_))
    }

    /// Returns `true` if `expr` is derived from a local `CString` variable's `.asPtr()` call.
    fn is_local_cstring_derived_ptr(&self, expr: &Expr) -> bool {
        let mut cur = expr;
        loop {
            match &cur.kind {
                ExprKind::Parenthesized(inner) | ExprKind::Cast { expr: inner, .. } => cur = inner,
                ExprKind::Binary {
                    op: BinaryOp::Add | BinaryOp::Sub,
                    left,
                    ..
                } => {
                    if self.is_raw_pointer_expr(left) {
                        cur = left;
                    } else {
                        return false;
                    }
                }
                _ => break,
            }
        }
        if let ExprKind::Call { callee, .. } = &cur.kind {
            let callee_inner = unwrap_parens(callee);
            if self.module.resolution(callee_inner.id)
                == Some(Resolution::Member(self.model.prelude.cstring_as_ptr))
            {
                return true;
            }
        }
        if let ExprKind::Ident(_) = &cur.kind {
            if let Some(Resolution::Symbol(sym_id)) = self.module.resolution(cur.id) {
                return self.cstring_ptr_locals.contains(&sym_id);
            }
        }
        false
    }
}

/// Concatenates export-level and declaration-level attributes preserving declaration order.
fn merge_attrs(a: &[Attribute], b: &[Attribute]) -> Vec<Attribute> {
    let mut out = Vec::with_capacity(a.len() + b.len());
    out.extend_from_slice(a);
    out.extend_from_slice(b);
    out
}

/// Extracts a non-empty string literal value from an attribute expression.
fn extract_non_empty_string(expr: &Expr) -> Option<String> {
    if let ExprKind::Literal(lit) = &expr.kind {
        if let LiteralKind::String(s) = &lit.kind {
            if !s.value.is_empty() {
                return Some(s.value.clone());
            }
        }
    }
    None
}

/// Returns `true` if the AST type node directly names `VaList`.
fn is_va_list_type_ast(ty: &Type) -> bool {
    match &ty.kind {
        TypeKind::Reference(tr) => {
            tr.name.parts.len() == 1 && tr.name.parts[0].as_str() == "VaList"
        }
        _ => false,
    }
}
