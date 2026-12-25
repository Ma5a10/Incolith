// Copyright (c) 2026 ma5a10
//
// This Source Code Form is subject to the terms of the Mozilla Public
// License, v. 2.0. If a copy of the MPL was not distributed with this
// file, You can obtain one at https://mozilla.org/MPL/2.0/.

//! Strict side-table completeness verifier and integration tests for `incolith_sema`.
//!
//! Ensures that every error-free module populates concrete types (no dummy, error, or
//! unresolved inference vars), resolutions, closure capture lists, generic instantiations,
//! and sub-node `span_symbols` across the entire AST.

use std::sync::Arc;

use incolith_ast::{
    AnonymousStructMember, Argument, ArrayElement, ArraySize, ArrowBody, BindingTarget, Block,
    ClassMember, Decl, DeclKind, EnumVariant, ExportKind, Expr, ExprKind, ExternMember, ForInit,
    ForStmt, ImportClause, InterfaceMember, ObjectMatchProp, ObjectMember, ObjectPatternProp,
    ParameterList, Pattern, PatternKind, Program, PropertyName, ReturnType, SizeofTarget,
    SourceElement, Stmt, StmtKind, StructFieldInit, StructFieldPattern, StructMember, SwitchCase,
    SwitchExprArm, TemplateStringPart, Type, TypeKind, TypeParameters, TypeReference,
};
use incolith_diag::SourceMap;
use incolith_parse::parse;
use incolith_sema::{
    analyze, analyze_with_resolver, InMemoryModuleResolver, ModuleId, ModuleSema, Resolution,
    SemanticModel, TyId,
};

/// Returns the textual name of a [`incolith_ast::ClassElementName`].
fn class_elem_name(name: &incolith_ast::ClassElementName) -> &str {
    match name {
        incolith_ast::ClassElementName::Ident(id) => id.as_str(),
        incolith_ast::ClassElementName::Private(pid) => pid.as_str(),
    }
}

/// Returns the textual name of a [`incolith_ast::MemberProperty`].
fn member_prop_name(prop: &incolith_ast::MemberProperty) -> &str {
    match prop {
        incolith_ast::MemberProperty::Ident(id) => id.as_str(),
        incolith_ast::MemberProperty::Private(pid) => pid.as_str(),
    }
}

/// Asserts that `module_id`'s semantic side-table is strictly complete for `program`.
pub(crate) fn assert_side_table_complete(
    program: &Program,
    model: &SemanticModel,
    module_id: ModuleId,
) {
    let module = model
        .module(module_id)
        .expect("target module must exist in SemanticModel");
    let mut verifier = CompletenessVerifier {
        model,
        module,
        violations: Vec::new(),
    };
    verifier.visit_program(program);
    assert!(
        verifier.violations.is_empty(),
        "side-table completeness violations in module `{}` ({}):\n{}",
        module.name,
        verifier.violations.len(),
        verifier.violations.join("\n")
    );
}

/// AST walker collecting every missing or unresolved side-table entry.
struct CompletenessVerifier<'a> {
    model: &'a SemanticModel,
    module: &'a ModuleSema,
    violations: Vec<String>,
}

impl<'a> CompletenessVerifier<'a> {
    /// Checks that `ty` is concrete (not dummy, not `Ty::Error`, and has no unresolved vars).
    fn check_concrete_ty(&mut self, context: &str, ty: Option<TyId>) {
        let Some(ty) = ty else {
            self.violations
                .push(format!("missing node_type: {}", context));
            return;
        };
        if ty.is_dummy() {
            self.violations
                .push(format!("dummy node_type: {}", context));
            return;
        }
        if self.model.types.is_error(ty) {
            self.violations
                .push(format!("Ty::Error node_type: {}", context));
            return;
        }
        if self.model.types.contains_unresolved(ty) {
            let formatted = self.model.types.format_ty(ty, &self.model.symbols);
            self.violations.push(format!(
                "unresolved inference var in node_type (`{}`): {}",
                formatted, context
            ));
        }
    }

    /// Checks that `span` has a recorded `span_symbol`.
    fn check_span_symbol(&mut self, context: &str, span: incolith_ast::Span) {
        if span.is_dummy() {
            return;
        }
        if self.module.span_symbol(span).is_none() {
            self.violations.push(format!(
                "missing span_symbol at {}..{}: {}",
                span.start, span.end, context
            ));
        }
    }

    /// Checks all top-level elements in `program`.
    fn visit_program(&mut self, program: &Program) {
        for elem in &program.elements {
            match elem {
                SourceElement::Import(imp) => {
                    if let Some(clause) = &imp.clause {
                        match clause {
                            ImportClause::Named(specs) => {
                                for spec in specs {
                                    let local_span = spec
                                        .alias
                                        .as_ref()
                                        .map(|a| a.span)
                                        .unwrap_or(spec.name.span);
                                    self.check_span_symbol(
                                        &format!("import specifier `{}`", spec.name.as_str()),
                                        local_span,
                                    );
                                }
                            }
                            ImportClause::Namespace(ns) => {
                                self.check_span_symbol(
                                    &format!("import namespace `{}`", ns.as_str()),
                                    ns.span,
                                );
                            }
                            ImportClause::Default {
                                default_name,
                                named,
                            } => {
                                self.check_span_symbol(
                                    &format!("import default `{}`", default_name.as_str()),
                                    default_name.span,
                                );
                                for spec in named {
                                    let local_span = spec
                                        .alias
                                        .as_ref()
                                        .map(|a| a.span)
                                        .unwrap_or(spec.name.span);
                                    self.check_span_symbol(
                                        &format!("import specifier `{}`", spec.name.as_str()),
                                        local_span,
                                    );
                                }
                            }
                        }
                    }
                }
                SourceElement::Export(exp) => match &exp.kind {
                    ExportKind::Decl(d) => self.visit_decl(d),
                    ExportKind::Named { specifiers, .. } => {
                        for spec in specifiers {
                            let _ = spec;
                        }
                    }
                    ExportKind::Default(expr) => self.visit_expr(expr),
                },
                SourceElement::Decl(d) => self.visit_decl(d),
                SourceElement::Stmt(s) => self.visit_stmt(s),
            }
        }
    }

    /// Checks a generic type parameter list.
    fn visit_type_params(&mut self, tps: Option<&TypeParameters>) {
        let Some(tps) = tps else {
            return;
        };
        for tp in &tps.params {
            self.check_span_symbol(
                &format!("type parameter `{}`", tp.name.as_str()),
                tp.name.span,
            );
            if let Some(c) = &tp.constraint {
                self.visit_type(c);
            }
            if let Some(d) = &tp.default {
                self.visit_type(d);
            }
        }
    }

    /// Checks a declaration node and its nested members, types, and bodies.
    fn visit_decl(&mut self, decl: &Decl) {
        match &decl.kind {
            DeclKind::Function(f) => {
                self.check_span_symbol(&format!("function `{}`", f.name.as_str()), f.name.span);
                self.visit_type_params(f.type_parameters.as_ref());
                self.visit_param_list(&f.params);
                if let Some(rt) = &f.return_type {
                    self.visit_return_type(rt);
                }
                if let Some(body) = &f.body {
                    self.visit_block(body);
                }
            }
            DeclKind::Struct(st) => {
                self.check_span_symbol(&format!("struct `{}`", st.name.as_str()), st.name.span);
                self.visit_type_params(st.type_parameters.as_ref());
                for imp in &st.implements {
                    self.visit_type_reference(imp);
                }
                for m in &st.members {
                    match m {
                        StructMember::Field(field) => {
                            self.check_span_symbol(
                                &format!(
                                    "struct field `{}.{}`",
                                    st.name.as_str(),
                                    field.name.as_str()
                                ),
                                field.name.span,
                            );
                            if let Some(ty) = &field.ty {
                                self.visit_type(ty);
                            }
                            if let Some(init) = &field.init {
                                self.visit_expr(init);
                            }
                        }
                        StructMember::Constructor(ctor) => {
                            self.visit_param_list(&ctor.params);
                            self.visit_block(&ctor.body);
                        }
                        StructMember::Method(method) => {
                            self.check_span_symbol(
                                &format!(
                                    "struct method `{}.{}`",
                                    st.name.as_str(),
                                    method.name.as_str()
                                ),
                                method.name.span,
                            );
                            self.visit_type_params(method.type_parameters.as_ref());
                            self.visit_param_list(&method.params);
                            if let Some(rt) = &method.return_type {
                                self.visit_return_type(rt);
                            }
                            self.visit_block(&method.body);
                        }
                    }
                }
            }
            DeclKind::Class(cls) => {
                self.check_span_symbol(
                    &format!("class `{}`", class_elem_name(&cls.name)),
                    cls.name.span(),
                );
                self.visit_type_params(cls.type_parameters.as_ref());
                if let Some(ext) = &cls.extends {
                    self.visit_type_reference(ext);
                }
                for imp in &cls.implements {
                    self.visit_type_reference(imp);
                }
                for m in &cls.members {
                    match m {
                        ClassMember::Field(field) => {
                            self.check_span_symbol(
                                &format!(
                                    "class field `{}.{}`",
                                    class_elem_name(&cls.name),
                                    class_elem_name(&field.name)
                                ),
                                field.name.span(),
                            );
                            if let Some(ty) = &field.ty {
                                self.visit_type(ty);
                            }
                            if let Some(init) = &field.init {
                                self.visit_expr(init);
                            }
                        }
                        ClassMember::Constructor(ctor) => {
                            self.visit_param_list(&ctor.params);
                            self.visit_block(&ctor.body);
                        }
                        ClassMember::Method(method) => {
                            self.check_span_symbol(
                                &format!(
                                    "class method `{}.{}`",
                                    class_elem_name(&cls.name),
                                    class_elem_name(&method.name)
                                ),
                                method.name.span(),
                            );
                            self.visit_type_params(method.type_parameters.as_ref());
                            self.visit_param_list(&method.params);
                            if let Some(rt) = &method.return_type {
                                self.visit_return_type(rt);
                            }
                            self.visit_block(&method.body);
                        }
                        ClassMember::GetterSetter(gs) => {
                            self.check_span_symbol(
                                &format!(
                                    "class accessor `{}.{}`",
                                    class_elem_name(&cls.name),
                                    class_elem_name(&gs.name)
                                ),
                                gs.name.span(),
                            );
                            self.visit_param_list(&gs.params);
                            if let Some(rt) = &gs.return_type {
                                self.visit_type(rt);
                            }
                            self.visit_block(&gs.body);
                        }
                    }
                }
            }
            DeclKind::Interface(iface) => {
                self.check_span_symbol(
                    &format!("interface `{}`", iface.name.as_str()),
                    iface.name.span,
                );
                self.visit_type_params(iface.type_parameters.as_ref());
                for ext in &iface.extends {
                    self.visit_type_reference(ext);
                }
                for m in &iface.members {
                    match m {
                        InterfaceMember::Property(prop) => {
                            self.check_span_symbol(
                                &format!(
                                    "interface prop `{}.{}`",
                                    iface.name.as_str(),
                                    prop.name.as_str()
                                ),
                                prop.name.span,
                            );
                            self.visit_type(&prop.ty);
                        }
                        InterfaceMember::Method(method) => {
                            self.check_span_symbol(
                                &format!(
                                    "interface method `{}.{}`",
                                    iface.name.as_str(),
                                    method.name.as_str()
                                ),
                                method.name.span,
                            );
                            self.visit_type_params(method.type_parameters.as_ref());
                            self.visit_param_list(&method.params);
                            self.visit_return_type(&method.return_type);
                        }
                        InterfaceMember::Index(idx) => {
                            self.visit_type(&idx.value_type);
                        }
                    }
                }
            }
            DeclKind::Enum(en) => {
                self.check_span_symbol(&format!("enum `{}`", en.name.as_str()), en.name.span);
                self.visit_type_params(en.type_parameters.as_ref());
                for v in &en.variants {
                    match v {
                        EnumVariant::Tuple { name, payload, .. } => {
                            self.check_span_symbol(
                                &format!("enum variant `{}.{}`", en.name.as_str(), name.as_str()),
                                name.span,
                            );
                            for p in payload {
                                self.visit_type(&p.ty);
                            }
                        }
                        EnumVariant::Value { name, value, .. } => {
                            self.check_span_symbol(
                                &format!("enum variant `{}.{}`", en.name.as_str(), name.as_str()),
                                name.span,
                            );
                            if let Some(val) = value {
                                self.visit_expr(val);
                            }
                        }
                    }
                }
            }
            DeclKind::TypeAlias(ta) => {
                self.check_span_symbol(&format!("type alias `{}`", ta.name.as_str()), ta.name.span);
                self.visit_type_params(ta.type_parameters.as_ref());
                self.visit_type(&ta.ty);
            }
            DeclKind::Variable(vs) => {
                for vd in &vs.declarations {
                    self.visit_binding_target(&vd.target);
                    if let Some(ty) = &vd.ty {
                        self.visit_type(ty);
                    }
                    if let Some(init) = &vd.init {
                        self.visit_expr(init);
                    }
                }
            }
            DeclKind::Using(us) => {
                self.check_span_symbol(&format!("using `{}`", us.name.as_str()), us.name.span);
                if let Some(ty) = &us.ty {
                    self.visit_type(ty);
                }
                self.visit_expr(&us.init);
            }
            DeclKind::ExternBlock(eb) => {
                for m in &eb.members {
                    match m {
                        ExternMember::Function(ef) => {
                            self.check_span_symbol(
                                &format!("extern fn `{}`", ef.name.as_str()),
                                ef.name.span,
                            );
                            for p in &ef.params.params {
                                self.visit_binding_target(&p.target);
                                if let Some(ty) = &p.ty {
                                    self.visit_type(ty);
                                }
                            }
                            if let Some(rest) = &ef.params.rest {
                                self.check_span_symbol(
                                    &format!("extern rest param `{}`", rest.name.as_str()),
                                    rest.name.span,
                                );
                                if let Some(ty) = &rest.ty {
                                    self.visit_type(ty);
                                }
                            }
                            if let Some(rt) = &ef.return_type {
                                self.visit_type(rt);
                            }
                        }
                        ExternMember::Variable(ev) => {
                            self.check_span_symbol(
                                &format!("extern var `{}`", ev.name.as_str()),
                                ev.name.span,
                            );
                            self.visit_type(&ev.ty);
                        }
                    }
                }
            }
            DeclKind::SingleExtern(se) => {
                self.check_span_symbol(
                    &format!("single extern fn `{}`", se.name.as_str()),
                    se.name.span,
                );
                for p in &se.params.params {
                    self.visit_binding_target(&p.target);
                    if let Some(ty) = &p.ty {
                        self.visit_type(ty);
                    }
                }
                if let Some(rest) = &se.params.rest {
                    self.check_span_symbol(
                        &format!("single extern rest param `{}`", rest.name.as_str()),
                        rest.name.span,
                    );
                    if let Some(ty) = &rest.ty {
                        self.visit_type(ty);
                    }
                }
                if let Some(rt) = &se.return_type {
                    self.visit_type(rt);
                }
                if let Some(body) = &se.body {
                    self.visit_block(body);
                }
            }
            DeclKind::Error => {
                self.violations
                    .push("unexpected DeclKind::Error".to_string());
            }
        }
    }

    /// Checks a parameter list's binding targets, type annotations, and defaults.
    fn visit_param_list(&mut self, params: &ParameterList) {
        for p in &params.params {
            self.visit_binding_target(&p.target);
            if let Some(ty) = &p.ty {
                self.visit_type(ty);
            }
            if let Some(def) = &p.default {
                self.visit_expr(def);
            }
        }
        if let Some(rest) = &params.rest {
            self.check_span_symbol(
                &format!("rest param `{}`", rest.name.as_str()),
                rest.name.span,
            );
            if let Some(ty) = &rest.ty {
                self.visit_type(ty);
            }
        }
    }

    /// Checks a destructuring binding target and its nested patterns/defaults.
    fn visit_binding_target(&mut self, target: &BindingTarget) {
        match target {
            BindingTarget::Ident(ident) => {
                self.check_span_symbol(&format!("binding `{}`", ident.as_str()), ident.span);
            }
            BindingTarget::Wildcard(_) => {}
            BindingTarget::Tuple { elements, .. } => {
                for elem in elements {
                    self.visit_pattern(&elem.pattern);
                }
            }
            BindingTarget::Object { props, .. } => {
                for prop in props {
                    match prop {
                        ObjectPatternProp::Property {
                            name,
                            target,
                            default,
                            ..
                        } => {
                            if let Some(sub) = target {
                                self.visit_binding_target(sub);
                            } else {
                                self.check_span_symbol(
                                    &format!("object destructuring `{}`", name.as_str()),
                                    name.span,
                                );
                            }
                            if let Some(def) = default {
                                self.visit_expr(def);
                            }
                        }
                        ObjectPatternProp::Rest { target, .. } => {
                            self.check_span_symbol(
                                &format!("object rest `{}`", target.as_str()),
                                target.span,
                            );
                        }
                    }
                }
            }
        }
    }

    /// Checks every statement in `block`.
    fn visit_block(&mut self, block: &Block) {
        for stmt in &block.statements {
            self.visit_stmt(stmt);
        }
    }

    /// Checks a statement and all child nodes.
    fn visit_stmt(&mut self, stmt: &Stmt) {
        match &stmt.kind {
            StmtKind::Block(b) => self.visit_block(b),
            StmtKind::Variable(vs) => {
                for vd in &vs.declarations {
                    self.visit_binding_target(&vd.target);
                    if let Some(ty) = &vd.ty {
                        self.visit_type(ty);
                    }
                    if let Some(init) = &vd.init {
                        self.visit_expr(init);
                    }
                }
            }
            StmtKind::Using(us) => {
                self.check_span_symbol(
                    &format!("local using `{}`", us.name.as_str()),
                    us.name.span,
                );
                if let Some(ty) = &us.ty {
                    self.visit_type(ty);
                }
                self.visit_expr(&us.init);
            }
            StmtKind::If(ifs) => {
                self.visit_expr(&ifs.condition);
                self.visit_stmt(&ifs.then_branch);
                if let Some(el) = &ifs.else_branch {
                    self.visit_stmt(el);
                }
            }
            StmtKind::DoWhile(dw) => {
                self.visit_stmt(&dw.body);
                self.visit_expr(&dw.condition);
            }
            StmtKind::While(w) => {
                self.visit_expr(&w.condition);
                self.visit_stmt(&w.body);
            }
            StmtKind::For(fs) => match fs.as_ref() {
                ForStmt::Standard {
                    init,
                    test,
                    update,
                    body,
                } => {
                    if let Some(init) = init {
                        match init {
                            ForInit::Let(decls) | ForInit::Const(decls) => {
                                for vd in decls {
                                    self.visit_binding_target(&vd.target);
                                    if let Some(ty) = &vd.ty {
                                        self.visit_type(ty);
                                    }
                                    if let Some(e) = &vd.init {
                                        self.visit_expr(e);
                                    }
                                }
                            }
                            ForInit::Expr(exprs) => {
                                for e in exprs {
                                    self.visit_expr(e);
                                }
                            }
                        }
                    }
                    if let Some(t) = test {
                        self.visit_expr(t);
                    }
                    if let Some(upd) = update {
                        for e in upd {
                            self.visit_expr(e);
                        }
                    }
                    self.visit_stmt(body);
                }
                ForStmt::Iteration {
                    target,
                    iterable,
                    body,
                    ..
                } => {
                    self.visit_binding_target(target);
                    self.visit_expr(iterable);
                    self.visit_stmt(body);
                }
            },
            StmtKind::Switch(sw) => {
                self.visit_expr(&sw.target);
                for case in &sw.cases {
                    match case {
                        SwitchCase::Case {
                            pattern,
                            guard,
                            body,
                            ..
                        } => {
                            self.visit_pattern(pattern);
                            if let Some(g) = guard {
                                self.visit_expr(g);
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
            StmtKind::Return(r) => {
                if let Some(val) = &r.value {
                    self.visit_expr(val);
                }
            }
            StmtKind::Defer(d) => self.visit_stmt(&d.statement),
            StmtKind::Unsafe(u) => self.visit_block(&u.block),
            StmtKind::Decl(d) => self.visit_decl(d),
            StmtKind::Labeled(ls) => self.visit_stmt(&ls.statement),
            StmtKind::Expr(e) => self.visit_expr(e),
            StmtKind::Break(_) | StmtKind::Continue(_) | StmtKind::Debugger | StmtKind::Empty => {}
            StmtKind::Error => {
                self.violations
                    .push("unexpected StmtKind::Error".to_string());
            }
        }
    }

    /// Checks an expression's concrete type, required resolution, captures, and generic args.
    fn visit_expr(&mut self, expr: &Expr) {
        let ctx = format!(
            "expr {:?} at {}..{}",
            expr.id, expr.span.start, expr.span.end
        );
        let is_module_namespace = matches!(
            (&expr.kind, self.module.resolution(expr.id)),
            (ExprKind::Ident(_), Some(Resolution::Symbol(sym_id)))
                if matches!(
                    self.model.symbols.get(sym_id).kind,
                    incolith_sema::SymbolKind::ModuleNamespace { .. }
                )
        );
        if !is_module_namespace {
            self.check_concrete_ty(&ctx, self.module.node_type(expr.id));
        }

        if let Some(gen_args) = self.module.generic_instantiation(expr.id) {
            for (idx, &arg_ty) in gen_args.iter().enumerate() {
                self.check_concrete_ty(
                    &format!("generic_instantiation[{}] of {}", idx, ctx),
                    Some(arg_ty),
                );
            }
        }

        match &expr.kind {
            ExprKind::Ident(ident) => match self.module.resolution(expr.id) {
                Some(res) if res != Resolution::Error => {}
                other => self.violations.push(format!(
                    "missing/error resolution for ident `{}` ({}): {:?}",
                    ident.as_str(),
                    ctx,
                    other
                )),
            },
            ExprKind::Member {
                target, property, ..
            } => {
                match self.module.resolution(expr.id) {
                    Some(res) if res != Resolution::Error => {}
                    other => self.violations.push(format!(
                        "missing/error resolution for member `.{}` ({}): {:?}",
                        member_prop_name(property),
                        ctx,
                        other
                    )),
                }
                self.visit_expr(target);
            }
            ExprKind::New {
                callee,
                type_arguments,
                args,
            } => {
                match self.module.resolution(expr.id) {
                    Some(res) if res != Resolution::Error => {}
                    other => self.violations.push(format!(
                        "missing/error resolution for `new` ({}): {:?}",
                        ctx, other
                    )),
                }
                self.visit_expr(callee);
                if let Some(targs) = type_arguments {
                    for ty in &targs.args {
                        self.visit_type(ty);
                    }
                }
                if let Some(args) = args {
                    for Argument { expr: a, .. } in args {
                        self.visit_expr(a);
                    }
                }
            }
            ExprKind::StructInstantiation(si) => {
                match self.module.resolution(expr.id) {
                    Some(Resolution::Symbol(_) | Resolution::Type(_)) => {}
                    other => self.violations.push(format!(
                        "missing/invalid resolution for struct instantiation `{}` ({}): {:?}",
                        si.struct_name, ctx, other
                    )),
                }
                if let Some(targs) = &si.type_arguments {
                    for ty in &targs.args {
                        self.visit_type(ty);
                    }
                }
                for field in &si.fields {
                    match field {
                        StructFieldInit::Field { value, .. } => {
                            if let Some(v) = value {
                                self.visit_expr(v);
                            }
                        }
                        StructFieldInit::Spread { expr: e, .. } => self.visit_expr(e),
                    }
                }
            }
            ExprKind::ArrowFunction(arrow) => {
                if self.module.closure_captures(expr.id).is_none() {
                    self.violations
                        .push(format!("missing closure_captures for arrow ({})", ctx));
                }
                self.visit_param_list(&arrow.params);
                if let Some(rt) = &arrow.return_type {
                    self.visit_return_type(rt);
                }
                match &arrow.body {
                    ArrowBody::Expr(e) => self.visit_expr(e),
                    ArrowBody::Block(b) => self.visit_block(b),
                }
            }
            ExprKind::Literal(_)
            | ExprKind::This
            | ExprKind::Super
            | ExprKind::PredefinedTypeMember { .. } => {}
            ExprKind::Parenthesized(inner) => self.visit_expr(inner),
            ExprKind::Sequence(exprs) => {
                for e in exprs {
                    self.visit_expr(e);
                }
            }
            ExprKind::Array(elems) => {
                for ArrayElement { expr: e, .. } in elems {
                    self.visit_expr(e);
                }
            }
            ExprKind::Object(members) => {
                for m in members {
                    match m {
                        ObjectMember::Property { name, value, .. } => {
                            if let PropertyName::Computed(k) = name {
                                self.visit_expr(k);
                            }
                            self.visit_expr(value);
                        }
                        ObjectMember::Shorthand { name, .. } => {
                            self.check_span_symbol(
                                &format!("object shorthand `{}`", name.as_str()),
                                name.span,
                            );
                        }
                        ObjectMember::Spread { expr: e, .. } => self.visit_expr(e),
                        ObjectMember::Method(om) => {
                            self.visit_type_params(om.type_parameters.as_ref());
                            self.visit_param_list(&om.params);
                            if let Some(rt) = &om.return_type {
                                self.visit_return_type(rt);
                            }
                            self.visit_block(&om.body);
                        }
                    }
                }
            }
            ExprKind::Switch { target, arms } => {
                self.visit_expr(target);
                for arm in arms {
                    match arm {
                        SwitchExprArm::Case {
                            pattern,
                            guard,
                            body,
                            ..
                        } => {
                            self.visit_pattern(pattern);
                            if let Some(g) = guard {
                                self.visit_expr(g);
                            }
                            self.visit_expr(body);
                        }
                        SwitchExprArm::Default { body, .. } => self.visit_expr(body),
                    }
                }
            }
            ExprKind::Unsafe(b) => self.visit_block(b),
            ExprKind::Sizeof(target) => match target {
                SizeofTarget::Type(ty) => self.visit_type(ty),
                SizeofTarget::Expr(e) => self.visit_expr(e),
            },
            ExprKind::TemplateString(parts) => {
                for part in parts {
                    if let TemplateStringPart::Expr(e) = part {
                        self.visit_expr(e);
                    }
                }
            }
            ExprKind::Index { target, index, .. } => {
                self.visit_expr(target);
                self.visit_expr(index);
            }
            ExprKind::Call {
                callee,
                type_arguments,
                args,
            } => {
                self.visit_expr(callee);
                if let Some(targs) = type_arguments {
                    for ty in &targs.args {
                        self.visit_type(ty);
                    }
                }
                for Argument { expr: a, .. } in args {
                    self.visit_expr(a);
                }
            }
            ExprKind::UnaryPostfix { target, .. } | ExprKind::UnaryPrefix { target, .. } => {
                self.visit_expr(target);
            }
            ExprKind::Cast { expr: e, ty } | ExprKind::TypeTest { expr: e, ty } => {
                self.visit_expr(e);
                self.visit_type(ty);
            }
            ExprKind::Binary { left, right, .. } => {
                self.visit_expr(left);
                self.visit_expr(right);
            }
            ExprKind::Ternary {
                condition,
                then_expr,
                else_expr,
            } => {
                self.visit_expr(condition);
                self.visit_expr(then_expr);
                self.visit_expr(else_expr);
            }
            ExprKind::Assign { target, value, .. } => {
                self.visit_expr(target);
                self.visit_expr(value);
            }
            ExprKind::Error => {
                self.violations
                    .push(format!("unexpected ExprKind::Error ({})", ctx));
            }
        }
    }

    /// Checks a pattern node's concrete type, resolution, and nested patterns.
    fn visit_pattern(&mut self, pattern: &Pattern) {
        let ctx = format!(
            "pattern {:?} at {}..{}",
            pattern.id, pattern.span.start, pattern.span.end
        );
        self.check_concrete_ty(&ctx, self.module.node_type(pattern.id));

        match &pattern.kind {
            PatternKind::Wildcard | PatternKind::Literal(_) => {}
            PatternKind::Var { name, .. } => match self.module.resolution(pattern.id) {
                Some(Resolution::Symbol(_) | Resolution::EnumVariant(_)) => {}
                other => self.violations.push(format!(
                    "missing/invalid resolution for var pattern `{}` ({}): {:?}",
                    name.as_str(),
                    ctx,
                    other
                )),
            },
            PatternKind::Struct {
                struct_name,
                fields,
            } => {
                match self.module.resolution(pattern.id) {
                    Some(res) if res != Resolution::Error => {}
                    other => self.violations.push(format!(
                        "missing/error resolution for struct pattern `{}` ({}): {:?}",
                        struct_name, ctx, other
                    )),
                }
                for f in fields {
                    match f {
                        StructFieldPattern::Field { pattern: sub, .. } => {
                            self.visit_pattern(sub);
                        }
                        StructFieldPattern::Binding { name, .. } => {
                            self.check_span_symbol(
                                &format!("struct pattern binding `{}`", name.as_str()),
                                name.span,
                            );
                        }
                        StructFieldPattern::Rest(_) => {}
                    }
                }
            }
            PatternKind::Variant {
                variant_name,
                payload,
            } => {
                match self.module.resolution(pattern.id) {
                    Some(res) if res != Resolution::Error => {}
                    other => self.violations.push(format!(
                        "missing/error resolution for variant pattern `{}` ({}): {:?}",
                        variant_name, ctx, other
                    )),
                }
                for sub in payload {
                    self.visit_pattern(sub);
                }
            }
            PatternKind::Tuple(elems) => {
                for elem in elems {
                    self.visit_pattern(&elem.pattern);
                }
            }
            PatternKind::Object(props) => {
                for prop in props {
                    match prop {
                        ObjectMatchProp::Field {
                            pattern: sub,
                            default,
                            ..
                        } => {
                            self.visit_pattern(sub);
                            if let Some(d) = default {
                                self.visit_expr(d);
                            }
                        }
                        ObjectMatchProp::Binding { name, default, .. } => {
                            self.check_span_symbol(
                                &format!("object pattern binding `{}`", name.as_str()),
                                name.span,
                            );
                            if let Some(d) = default {
                                self.visit_expr(d);
                            }
                        }
                        ObjectMatchProp::Rest { target, .. } => {
                            if let Some(id) = target {
                                self.check_span_symbol(
                                    &format!("object pattern rest `{}`", id.as_str()),
                                    id.span,
                                );
                            }
                        }
                    }
                }
            }
            PatternKind::Error => {
                self.violations
                    .push(format!("unexpected PatternKind::Error ({})", ctx));
            }
        }
    }

    /// Checks a return type annotation or type predicate.
    fn visit_return_type(&mut self, rt: &ReturnType) {
        match rt {
            ReturnType::Type(ty) => self.visit_type(ty),
            ReturnType::Predicate(pred) => self.visit_type(&pred.ty),
        }
    }

    /// Checks a type reference's generic type arguments.
    fn visit_type_reference(&mut self, tref: &TypeReference) {
        if let Some(targs) = &tref.type_arguments {
            for ty in &targs.args {
                self.visit_type(ty);
            }
        }
    }

    /// Checks a type AST node's concrete type and resolution (for type references).
    fn visit_type(&mut self, ty: &Type) {
        let ctx = format!("type {:?} at {}..{}", ty.id, ty.span.start, ty.span.end);
        self.check_concrete_ty(&ctx, self.module.node_type(ty.id));

        match &ty.kind {
            TypeKind::Reference(tref) => {
                match self.module.resolution(ty.id) {
                    Some(res) if res != Resolution::Error => {}
                    other => self.violations.push(format!(
                        "missing/error resolution for type ref `{}` ({}): {:?}",
                        tref.name, ctx, other
                    )),
                }
                self.visit_type_reference(tref);
            }
            TypeKind::Predefined(_) | TypeKind::This => {}
            TypeKind::Pointer { elem, .. }
            | TypeKind::ReferenceType { elem, .. }
            | TypeKind::DynamicArray(elem)
            | TypeKind::Readonly(elem)
            | TypeKind::Optional(elem)
            | TypeKind::Parenthesized(elem) => self.visit_type(elem),
            TypeKind::FixedArray { elem, size } => {
                self.visit_type(elem);
                if let ArraySize::Expr(e) = size {
                    self.visit_expr(e);
                }
            }
            TypeKind::Tuple(elems) => {
                for e in elems {
                    self.visit_type(e);
                }
            }
            TypeKind::AnonymousStruct(members) => {
                for m in members {
                    match m {
                        AnonymousStructMember::Field(f) => self.visit_type(&f.ty),
                        AnonymousStructMember::Method(m) => {
                            self.visit_type_params(m.type_parameters.as_ref());
                            self.visit_param_list(&m.params);
                            self.visit_return_type(&m.return_type);
                        }
                    }
                }
            }
            TypeKind::Function(ft) => {
                self.visit_type_params(ft.type_parameters.as_ref());
                for p in &ft.params {
                    self.visit_type(&p.ty);
                }
                self.visit_return_type(&ft.return_type);
            }
            TypeKind::Error => {
                self.violations
                    .push(format!("unexpected TypeKind::Error ({})", ctx));
            }
        }
    }
}

/// Verifies strict side-table completeness across a rich single-file program covering
/// expressions, negative integer literals, generics, closures, pattern matching, anonymous
/// structs, dictionaries, optional chains, fixed arrays, async/await/spawn, and C-FFI.
#[test]
fn side_table_strictly_complete_single_file() {
    let src = r#"
import { FFI } from "incolith:ffi"

extern "C" {
    function abs(x: int): int
}

type Id = int

interface HasX {
    x: int
}

struct Vec2 {
    x: int
    y: int

    constructor(x: int, y: int) {
        this.x = x
        this.y = y
    }

    public scale(f: int) {
        this.x *= f
        this.y *= f
    }

    public getX(): int {
        return this.x
    }
}

class Counter implements HasX {
    public x: int
    private #secret: int

    constructor(x: int) {
        this.x = x
        this.#secret = 1
    }

    public get value(): int {
        return this.x + this.#secret
    }

    public set value(v: int) {
        this.x = v
    }
}

enum Event {
    Quit,
    Move(x: int, y: int),
}

function identity<T>(v: T): T {
    return v
}

function classify(ev: Event): int {
    return switch (ev) {
        case Quit => 0,
        case Move(let x, let y) => x + y,
    }
}

function makeAdder(step: int): (v: int) => int {
    let base = -10
    return (v) => v + step + base
}

async function compute(n: int): Promise<int> {
    let task = spawn(() => n + 1)
    return await task
}

function run(): int {
    let v = new Vec2(1, -2)
    v.scale(3)
    let v2 = Vec2 { x: 4, y: 5 }
    let c = new Counter(10)
    c.value = 20
    let id: Id = identity(c.value)
    let anon = { a: 1, b: "ok" }
    let dict = { "k": 100 }
    let maybeNum: int? = dict.k
    let unwrapped = maybeNum ?? 0
    let fixed: int[2] = [1, 2]
    let fl = fixed.length
    let sl = fixed.slice(0, 1)
    let sp = fixed.asReadonlySpan()
    let str = "hello"
    let strlen = str.length
    let ch = str[0]
    let opt = Some(v2)
    let ox = opt?.x
    let adder = makeAdder(5)
    let added = adder(unwrapped)
    let noCap = (x: int): int => x * 2
    let p = FFI.intoRaw(c)
    let back = unsafe { FFI.fromRaw<Counter>(p) }
    let a = unsafe { abs(-7) }
    let ev = Event.Move(1, 2)
    let evCode = classify(ev)
    let s = `sum=${id + anon.a + fl + sl.length + sp.length + strlen + added + noCap(1) + back.x + a + evCode + (ox ?? 0) + v.getX()}`
    if (s.length > 0 && ch == 'h') {
        return 0
    }
    return 1
}
"#;
    let mut sources = SourceMap::new();
    let fid = sources.add_file("complete.inh", src);
    let parsed = parse(src);
    assert!(
        !parsed.has_errors(),
        "parse errors: {:?}",
        parsed.to_diagnostics(fid)
    );
    let out = analyze(&parsed.program, fid);
    assert!(!out.has_errors(), "sema errors: {:?}", out.diagnostics());
    assert_side_table_complete(
        &parsed.program,
        &out.model,
        out.model.entry_module_id().unwrap(),
    );
}

/// Verifies strict side-table completeness across multi-file imports, namespaces, and `incolith_core`.
#[test]
fn side_table_strictly_complete_multi_file_and_core() {
    let lib_src = r#"
export struct Point {
    x: int
    y: int
}
export function makePoint(x: int, y: int): Point {
    return Point { x: x, y: y }
}
"#;
    let entry_src = r#"
import { Option, Result, Some, Ok } from "incolith_core"
import * as Geo from "./geo"
import { Point as P, makePoint } from "./geo"

function main(): int {
    let a: Geo.Point = Geo.makePoint(1, 2)
    let b: P = makePoint(a.x, a.y)
    let o: Option<int> = Some(b.x)
    let r: Result<int, string> = Ok(b.y)
    return (o ?? 0) + r.unwrapOr(0)
}
"#;

    let mut sources = SourceMap::new();
    let lib_fid = sources.add_file("geo.inh", lib_src);
    let lib_parsed = parse(lib_src);
    assert!(!lib_parsed.has_errors());
    let lib_prog = Arc::new(lib_parsed.program);

    let entry_fid = sources.add_file("main.inh", entry_src);
    let entry_parsed = parse(entry_src);
    assert!(!entry_parsed.has_errors());
    let entry_prog = Arc::new(entry_parsed.program);

    let mut resolver = InMemoryModuleResolver::new();
    resolver.add_module("geo.inh", lib_fid, Arc::clone(&lib_prog));
    resolver.add_module("main.inh", entry_fid, Arc::clone(&entry_prog));

    let out = analyze_with_resolver(
        "main.inh",
        Arc::clone(&entry_prog),
        entry_fid,
        &mut resolver,
    );
    assert!(!out.has_errors(), "sema errors: {:?}", out.diagnostics());

    let geo_mod_id = out.model.module_by_name("geo.inh").unwrap().module_id;
    let main_mod_id = out.model.entry_module_id().unwrap();
    assert_side_table_complete(&lib_prog, &out.model, geo_mod_id);
    assert_side_table_complete(&entry_prog, &out.model, main_mod_id);
}
