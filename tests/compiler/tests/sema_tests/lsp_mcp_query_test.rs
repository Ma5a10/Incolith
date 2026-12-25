// Copyright (c) 2026 ma5a10
//
// This Source Code Form is subject to the terms of the Mozilla Public
// License, v. 2.0. If a copy of the MPL was not distributed with this
// file, You can obtain one at https://mozilla.org/MPL/2.0/.

//! Integration tests for `incolith_sema::query` (hover, go-to-definition, MCP symbol
//! inspection, and lexical/member completions) across single-file, multi-file, and built-in
//! virtual modules (`"incolith_core"`, `"incolith:ffi"`).

use std::sync::Arc;

use incolith_diag::SourceMap;
use incolith_parse::parse;
use incolith_sema::{
    analyze, analyze_with_resolver, completions_at, find_symbols_by_name, goto_definition_at,
    hover_at, inspect_symbol, module_exported_symbols, InMemoryModuleResolver, SymbolKindTag,
    Visibility,
};

/// Returns the byte offset of the first occurrence of `needle` in `src`.
fn offset_of(src: &str, needle: &str) -> usize {
    src.find(needle)
        .unwrap_or_else(|| panic!("needle `{}` not found in source", needle))
}

/// Returns the byte offset of `needle` searching from `start`.
fn offset_from(src: &str, start: usize, needle: &str) -> usize {
    start
        + src[start..]
            .find(needle)
            .unwrap_or_else(|| panic!("needle `{}` not found after offset {}", needle, start))
}

/// Verifies hover reports accurate types, signatures, mutating flags, and flow narrowing.
#[test]
fn query_hover_types_signatures_and_narrowing() {
    let src = r#"
struct Counter {
    value: int

    public bump() {
        this.value += 1
    }

    public get(): int {
        return this.value
    }
}

function add(a: int, b: int): int {
    return a + b
}

function test(maybe: string?): int {
    let c = Counter { value: 0 }
    c.bump()
    let anon = { label: "ok", n: 42 }
    let sum = add(1, 2)
    if (maybe != null) {
        let len = maybe.length
        return sum + len + c.get() + anon.label.length
    }
    let fallback = maybe ?? "x"
    return sum + fallback.length
}
"#;
    let mut sources = SourceMap::new();
    let fid = sources.add_file("hover.inh", src);
    let parsed = parse(src);
    assert!(!parsed.has_errors());
    let out = analyze(&parsed.program, fid);
    assert!(!out.has_errors(), "sema errors: {:?}", out.diagnostics());
    let mod_id = out.model.entry_module_id().unwrap();

    // Mutating method hover.
    let bump_hover = hover_at(
        &out.model,
        mod_id,
        &parsed.program,
        offset_of(src, "c.bump") + 2,
    )
    .unwrap();
    assert!(bump_hover.is_mutating_method);
    assert_eq!(bump_hover.symbol_name.as_deref(), Some("bump"));

    // Read-only method hover.
    let get_hover = hover_at(
        &out.model,
        mod_id,
        &parsed.program,
        offset_of(src, "c.get") + 2,
    )
    .unwrap();
    assert!(!get_hover.is_mutating_method);
    assert_eq!(get_hover.symbol_name.as_deref(), Some("get"));

    // Function call target hover.
    let add_hover = hover_at(
        &out.model,
        mod_id,
        &parsed.program,
        offset_of(src, "add(1, 2)") + 1,
    )
    .unwrap();
    assert_eq!(add_hover.symbol_kind, Some(SymbolKindTag::Function));
    assert!(add_hover.signature.contains("function add"));

    // Anonymous struct field hover.
    let anon_hover = hover_at(
        &out.model,
        mod_id,
        &parsed.program,
        offset_of(src, "anon.label") + 5,
    )
    .unwrap();
    assert_eq!(anon_hover.ty_display, "string");

    // Narrowed `maybe` inside `if (maybe != null)` reports `string` instead of `string?`.
    let inside_off = offset_of(src, "maybe.length");
    let inside_hover = hover_at(&out.model, mod_id, &parsed.program, inside_off).unwrap();
    assert_eq!(inside_hover.ty_display, "string");
    assert!(inside_hover.signature.contains("narrowed: string"));

    // Outer `maybe` in `maybe ?? "x"` remains `string?`.
    let outside_off = offset_of(src, "maybe ??");
    let outside_hover = hover_at(&out.model, mod_id, &parsed.program, outside_off).unwrap();
    assert_eq!(outside_hover.ty_display, "string?");
}

/// Verifies single-file, cross-module, re-export, and built-in go-to-definition resolution.
#[test]
fn query_goto_definition_single_cross_module_and_builtin() {
    let base_src = r#"
export struct Point {
    x: int
    y: int
}
export function makePoint(x: int, y: int): Point {
    return Point { x: x, y: y }
}
"#;
    let reexport_src = r#"
export { Point, makePoint } from "./base"
"#;
    let main_src = r#"
import { Option, Some } from "incolith_core"
import { FFI } from "incolith:ffi"
import { Point, makePoint } from "./reexport"
import * as Base from "./base"

function useAll(): int {
    let p = makePoint(1, 2)
    let p2: Base.Point = Base.makePoint(p.x, p.y)
    let o: Option<int> = Some(p2.x)
    let _f = FFI
    return o ?? 0
}
"#;

    let mut sources = SourceMap::new();
    let base_fid = sources.add_file("base.inh", base_src);
    let reexp_fid = sources.add_file("reexport.inh", reexport_src);
    let main_fid = sources.add_file("main.inh", main_src);

    let base_prog = Arc::new(parse(base_src).program);
    let reexp_prog = Arc::new(parse(reexport_src).program);
    let main_prog = Arc::new(parse(main_src).program);

    let mut resolver = InMemoryModuleResolver::new();
    resolver.add_module("base.inh", base_fid, Arc::clone(&base_prog));
    resolver.add_module("reexport.inh", reexp_fid, Arc::clone(&reexp_prog));
    resolver.add_module("main.inh", main_fid, Arc::clone(&main_prog));

    let out = analyze_with_resolver("main.inh", Arc::clone(&main_prog), main_fid, &mut resolver);
    assert!(!out.has_errors(), "sema errors: {:?}", out.diagnostics());
    let main_mod = out.model.entry_module_id().unwrap();

    // Jump through re-export directly to `makePoint` declaration in `base.inh`.
    let call_off = offset_of(main_src, "makePoint(1, 2)") + 2;
    let fn_def = goto_definition_at(&out.model, main_mod, &main_prog, call_off).unwrap();
    assert_eq!(fn_def.file_id, base_fid);
    assert_eq!(fn_def.name, "makePoint");
    assert_eq!(fn_def.span.start, offset_of(base_src, "makePoint("));

    // Jump via namespace member `Base.Point` to `Point` in `base.inh`.
    let ns_type_off = offset_of(main_src, "Base.Point") + 6;
    let pt_def = goto_definition_at(&out.model, main_mod, &main_prog, ns_type_off).unwrap();
    assert_eq!(pt_def.file_id, base_fid);
    assert_eq!(pt_def.name, "Point");
    assert_eq!(pt_def.span.start, offset_of(base_src, "Point {"));

    // Jump on `Option` and `FFI` identifies built-in symbols.
    let opt_def = goto_definition_at(
        &out.model,
        main_mod,
        &main_prog,
        offset_of(main_src, "Option<int>") + 1,
    )
    .unwrap();
    assert!(opt_def.is_builtin);
    assert_eq!(opt_def.name, "Option");

    let ffi_def = goto_definition_at(
        &out.model,
        main_mod,
        &main_prog,
        offset_of(main_src, "let _f = FFI") + 9,
    )
    .unwrap();
    assert!(ffi_def.is_builtin);
    assert_eq!(ffi_def.name, "FFI");
}

/// Verifies MCP symbol inspection exposes inheritance, visibility, mutating methods,
/// `#[repr(...)]`, enum variants, `ExternMeta`, and module export lists.
#[test]
fn query_inspect_symbol_and_module_exports() {
    let src = r#"
interface Drawable {
    draw(): void
}

#[repr(packed)]
export struct Packet {
    header: ushort
    mutField: int

    public touch() {
        this.mutField += 1
    }
}

export class Base {}

export class Widget extends Base implements Drawable {
    public label: string = ""
    protected depth: int = 0
    private secret: int = 1
    public draw() {}
}

export enum Action {
    Idle,
    Move(x: int, y: int),
}

#[link(name = "mylib")]
extern "C" {
    #[link_name = "c_ping"]
    function ping(): int
}
"#;
    let mut sources = SourceMap::new();
    let fid = sources.add_file("inspect.inh", src);
    let parsed = parse(src);
    assert!(!parsed.has_errors());
    let out = analyze(&parsed.program, fid);
    assert!(!out.has_errors(), "sema errors: {:?}", out.diagnostics());
    let mod_id = out.model.entry_module_id().unwrap();

    // Struct repr + mutating method flag.
    let pkt = &find_symbols_by_name(&out.model, "Packet")[0];
    assert_eq!(pkt.kind, SymbolKindTag::Struct);
    assert!(pkt.struct_repr.unwrap().is_packed);
    let touch = pkt.members.iter().find(|m| m.name == "touch").unwrap();
    assert!(touch.is_mutating);

    // Class inheritance, implements, and member visibility.
    let widget = &find_symbols_by_name(&out.model, "Widget")[0];
    assert_eq!(widget.base_class.as_deref(), Some("Base"));
    assert_eq!(widget.implements, vec!["Drawable"]);
    assert_eq!(
        widget
            .members
            .iter()
            .find(|m| m.name == "label")
            .unwrap()
            .visibility,
        Visibility::Public
    );
    assert_eq!(
        widget
            .members
            .iter()
            .find(|m| m.name == "depth")
            .unwrap()
            .visibility,
        Visibility::Protected
    );
    assert_eq!(
        widget
            .members
            .iter()
            .find(|m| m.name == "secret")
            .unwrap()
            .visibility,
        Visibility::Private
    );

    // Enum variants with payloads.
    let action = &find_symbols_by_name(&out.model, "Action")[0];
    assert_eq!(action.variants.len(), 2);
    let move_v = action.variants.iter().find(|v| v.name == "Move").unwrap();
    assert_eq!(move_v.payload_types.len(), 2);

    // Extern metadata.
    let ping = &find_symbols_by_name(&out.model, "ping")[0];
    let meta = ping.extern_meta.as_ref().expect("extern_meta must be set");
    assert_eq!(meta.abi, "C");
    assert_eq!(meta.link_name.as_deref(), Some("c_ping"));
    assert_eq!(meta.link_libs, vec!["mylib"]);

    // Module exports list is sorted deterministically.
    let exports = module_exported_symbols(&out.model, mod_id);
    let export_names: Vec<&str> = exports.iter().map(|e| e.name.as_str()).collect();
    assert_eq!(export_names, vec!["Action", "Base", "Packet", "Widget"]);
    assert_eq!(inspect_symbol(&out.model, pkt.symbol).name, "Packet");
}

/// Verifies lexical scoping/shadowing completions and visibility-filtered member completions
/// across classes, subclasses, structs, strings, fixed arrays, enums, and namespaces.
#[test]
fn query_completions_lexical_and_member() {
    let src = r#"
import * as Core from "incolith_core"

enum Color {
    Red,
    Blue,
}

class Base {
    public pubField: int = 1
    protected protField: int = 2
    private privField: int = 3
    #hashField: int = 4

    public insideBase(): int {
        let localInBase = this.pubField
        return localInBase
    }
}

class Sub extends Base {
    public insideSub(): int {
        return this.protField
    }
}

function test(param: int): int {
    let outerVar = param
    {
        let innerVar = outerVar
        let outerVar = "shadowed"
        let _len = outerVar.length
    }
    let b = new Base()
    let _p = b.pubField
    let _c = Color.Red
    let arr: int[2] = [1, 2]
    let _al = arr.length
    let _o: Core.Option<int> = Core.None
    return outerVar
}
"#;
    let mut sources = SourceMap::new();
    let fid = sources.add_file("comp.inh", src);
    let parsed = parse(src);
    assert!(!parsed.has_errors());
    let out = analyze(&parsed.program, fid);
    assert!(!out.has_errors(), "sema errors: {:?}", out.diagnostics());
    let mod_id = out.model.entry_module_id().unwrap();

    // Lexical completion inside inner block includes `innerVar`, shadowed `outerVar: string`, and Prelude.
    let inner_off = offset_of(src, "let _len");
    let lex_items = completions_at(&out.model, mod_id, &parsed.program, inner_off);
    assert!(lex_items.iter().any(|i| i.label == "innerVar"));
    let shadowed = lex_items.iter().find(|i| i.label == "outerVar").unwrap();
    assert!(
        shadowed.detail.contains("string"),
        "expected shadowed binding: {}",
        shadowed.detail
    );
    assert!(lex_items.iter().any(|i| i.label == "console"));

    // Member completion inside Base sees public, protected, private, and #hashField.
    let in_base_off = offset_of(src, "this.pubField") + 6;
    let base_items: Vec<String> = completions_at(&out.model, mod_id, &parsed.program, in_base_off)
        .into_iter()
        .map(|i| i.label)
        .collect();
    for expected in [
        "pubField",
        "protField",
        "privField",
        "#hashField",
        "toString",
    ] {
        assert!(
            base_items.iter().any(|l| l == expected),
            "missing `{}` in Base completions: {:?}",
            expected,
            base_items
        );
    }

    // Member completion inside Sub sees public and protected, NOT private or #hashField.
    let in_sub_off = offset_of(src, "this.protField") + 6;
    let sub_items: Vec<String> = completions_at(&out.model, mod_id, &parsed.program, in_sub_off)
        .into_iter()
        .map(|i| i.label)
        .collect();
    assert!(sub_items.iter().any(|l| l == "pubField"));
    assert!(sub_items.iter().any(|l| l == "protField"));
    assert!(!sub_items.iter().any(|l| l == "privField"));
    assert!(!sub_items.iter().any(|l| l == "#hashField"));

    // Member completion outside Base sees only public members.
    let out_base_off = offset_of(src, "b.pubField") + 3;
    let ext_items: Vec<String> = completions_at(&out.model, mod_id, &parsed.program, out_base_off)
        .into_iter()
        .map(|i| i.label)
        .collect();
    assert!(ext_items.iter().any(|l| l == "pubField"));
    assert!(!ext_items.iter().any(|l| l == "protField"));
    assert!(!ext_items.iter().any(|l| l == "privField"));

    // Enum variant completion.
    let enum_off = offset_of(src, "Color.Red") + 6;
    let enum_items: Vec<String> = completions_at(&out.model, mod_id, &parsed.program, enum_off)
        .into_iter()
        .map(|i| i.label)
        .collect();
    assert_eq!(enum_items, vec!["Blue", "Red"]);

    // Fixed array member completion.
    let arr_off = offset_of(src, "arr.length") + 4;
    let arr_items: Vec<String> = completions_at(&out.model, mod_id, &parsed.program, arr_off)
        .into_iter()
        .map(|i| i.label)
        .collect();
    for expected in ["asReadonlySpan", "asSpan", "length", "slice"] {
        assert!(arr_items.iter().any(|l| l == expected));
    }

    // Namespace completion on `import * as Core from "incolith_core"`.
    let core_off = offset_from(src, offset_of(src, "Core.None"), ".") + 1;
    let core_items: Vec<String> = completions_at(&out.model, mod_id, &parsed.program, core_off)
        .into_iter()
        .map(|i| i.label)
        .collect();
    for expected in [
        "Array", "Channel", "Map", "Object", "Option", "Result", "console", "panic",
    ] {
        assert!(
            core_items.iter().any(|l| l == expected),
            "missing `{}` in Core completions: {:?}",
            expected,
            core_items
        );
    }
}
