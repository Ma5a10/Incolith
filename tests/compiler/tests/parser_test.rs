// Copyright (c) 2026 ma5a10
//
// This Source Code Form is subject to the terms of the Mozilla Public
// License, v. 2.0. If a copy of the MPL was not distributed with this
// file, You can obtain one at https://mozilla.org/MPL/2.0/.

use incolith_ast::{
    AccessorKind, AnonymousStructMember, ArraySize, ArrowBody, AssignOp, AttributeInput, BinaryOp,
    BindingTarget, Block, ClassElementName, ClassMember, DeclKind, EnumVariant, ExportKind, Expr,
    ExprKind, ExternMember, ForInit, ForIterationKind, ForStmt, ImportClause, InterfaceMember,
    LiteralKind, LiteralSign, MemberProperty, NodeId, ObjectMatchProp, ObjectMember,
    ObjectPatternProp, Pattern, PatternKind, PostfixUnaryOp, PredefinedType, PrefixUnaryOp,
    PropertyName, Radix, ReturnType, SizeofTarget, SourceElement, Span, Stmt, StmtKind,
    StructFieldInit, StructFieldPattern, StructMember, SwitchCase, SwitchExprArm,
    TemplateStringPart, Type, TypeKind, VarModifier,
};
use incolith_lexer::TokenKind;
use incolith_parse::{parse, parse_expr, ParseError, ParseErrorKind, ParseOutput, Parser};

fn parse_expr_ok(source: &str) -> Expr {
    let mut parser = Parser::new(source);
    let expr = parser.parse_expr().expect("expression should parse");
    assert!(
        parser.errors().is_empty(),
        "unexpected parse errors for `{}`: {:?}",
        source,
        parser.errors()
    );
    assert!(
        parser.is_eof(),
        "expected EOF after `{}`, found {:?}",
        source,
        parser.current()
    );
    expr
}

#[test]
fn test_trivia_filtering_and_leading_newline_across_comments() {
    let source = "let a = 1 // trailing comment\n/* block */\nlet b = 2 /* inline */ let c = 3";
    let mut parser = Parser::new(source);

    // First statement tokens: `let`, `a`, `=`, `1`
    assert_eq!(parser.bump().kind, TokenKind::Let);
    assert_eq!(parser.bump().kind, TokenKind::Identifier);
    assert_eq!(parser.bump().kind, TokenKind::Assign);
    assert_eq!(parser.bump().kind, TokenKind::IntegerLiteral);

    // Comments are skipped; `let` on the new line keeps `has_leading_newline = true`.
    let tok_let_b = parser.current();
    assert_eq!(tok_let_b.kind, TokenKind::Let);
    assert!(tok_let_b.has_leading_newline);
    parser.bump(); // let
    assert_eq!(parser.current_slice(), "b");
    parser.bump(); // b
    parser.bump(); // =
    parser.bump(); // 2

    // Inline block comment without a newline keeps `has_leading_newline = false`.
    let tok_let_c = parser.current();
    assert_eq!(tok_let_c.kind, TokenKind::Let);
    assert!(!tok_let_c.has_leading_newline);
}

#[test]
fn test_cursor_lookahead_and_span_merge() {
    let mut parser = Parser::new("get value");

    assert!(parser.at_ident_str("get"));
    assert!(!parser.at_ident_str("set"));
    assert_eq!(parser.peek_kind(1), TokenKind::Identifier);
    assert_eq!(parser.peek_kind(2), TokenKind::Eof);

    let first = parser.expect(TokenKind::Identifier, "accessor").unwrap();
    let second = parser
        .expect(TokenKind::Identifier, "property name")
        .unwrap();
    let full = parser.span_from(first.span);

    assert_eq!(full, Span::new(first.span.start, second.span.end));
    assert_eq!(parser.slice(full), "get value");
    assert!(parser.is_eof());
}

#[test]
fn test_checkpoint_and_restore_rolls_back_cursor_and_errors() {
    let mut parser = Parser::new("a + b");
    let cp = parser.checkpoint();

    assert_eq!(parser.bump().kind, TokenKind::Identifier);
    assert_eq!(parser.bump().kind, TokenKind::Plus);
    parser.report_error(ParseError::syntax(
        "speculative error",
        parser.current_span(),
    ));
    assert_eq!(parser.errors().len(), 1);
    assert_eq!(parser.current_slice(), "b");

    parser.restore(cp);
    assert_eq!(parser.current_slice(), "a");
    assert!(parser.errors().is_empty());
}

#[test]
fn test_generic_gt_splitting_for_nested_generics() {
    // 1. `>>` splits into two `>` tokens.
    let mut parser = Parser::new("Array<Array<int>>");
    assert_eq!(parser.bump().kind, TokenKind::Identifier); // Array
    assert_eq!(parser.bump().kind, TokenKind::LessThan); // <
    assert_eq!(parser.bump().kind, TokenKind::Identifier); // Array
    assert_eq!(parser.bump().kind, TokenKind::LessThan); // <
    assert_eq!(parser.bump().kind, TokenKind::TypeInt); // int

    let inner_gt = parser.expect_generic_gt("'>'").unwrap();
    assert_eq!(parser.slice(inner_gt), ">");
    assert_eq!(parser.current_kind(), TokenKind::GreaterThan);

    let outer_gt = parser.expect_generic_gt("'>'").unwrap();
    assert_eq!(parser.slice(outer_gt), ">");
    assert!(parser.is_eof());

    // 2. `>>>` splits into three `>` tokens, and `>=` splits into `>` + `=`.
    let mut parser2 = Parser::new("Box<Box<Box<int>>>=1");
    for _ in 0..7 {
        parser2.bump(); // Box < Box < Box < int
    }
    let gt1 = parser2.expect_generic_gt("'>'").unwrap();
    let gt2 = parser2.expect_generic_gt("'>'").unwrap();
    let gt3 = parser2.expect_generic_gt("'>'").unwrap();
    assert_eq!(parser2.slice(gt1), ">");
    assert_eq!(parser2.slice(gt2), ">");
    assert_eq!(parser2.slice(gt3), ">");
    assert_eq!(parser2.bump().kind, TokenKind::Assign);
    assert_eq!(parser2.bump().kind, TokenKind::IntegerLiteral);
    assert!(parser2.is_eof());

    // 3. `Checkpoint` restores unsplit `>>` after speculative generic split.
    let mut parser3 = Parser::new("a >> b");
    parser3.bump(); // a
    let cp = parser3.checkpoint();
    assert!(parser3.eat_generic_gt().is_some());
    assert_eq!(parser3.current_kind(), TokenKind::GreaterThan);
    parser3.restore(cp);
    assert_eq!(parser3.current_kind(), TokenKind::ShiftRight);
}

#[test]
fn test_parse_eos_swift_style_rules() {
    // 1. Explicit semicolon is consumed.
    let mut p1 = Parser::new("1; 2");
    p1.bump(); // 1
    assert!(p1.parse_eos().is_ok());
    assert_eq!(p1.current_slice(), "2");

    // 2. Newline terminates statement without consuming the next token.
    let mut p2 = Parser::new("1\n2");
    p2.bump(); // 1
    assert!(p2.parse_eos().is_ok());
    assert_eq!(p2.current_slice(), "2");

    // 3. Close brace and EOF terminate statement without consuming.
    let mut p3 = Parser::new("{ 1 }");
    p3.bump(); // {
    p3.bump(); // 1
    assert!(p3.parse_eos().is_ok());
    assert_eq!(p3.current_kind(), TokenKind::CloseBrace);

    let mut p4 = Parser::new("1");
    p4.bump(); // 1
    assert!(p4.parse_eos().is_ok());
    assert!(p4.is_eof());

    // 4. Two statements on the same line without ';' trigger ExpectedEos.
    let mut p5 = Parser::new("1 2");
    p5.bump(); // 1
    let err = p5.parse_eos().expect_err("expected EOS error on same line");
    assert_eq!(
        *err.kind(),
        ParseErrorKind::ExpectedEos {
            found: TokenKind::IntegerLiteral
        }
    );
}

#[test]
fn test_error_recovery_synchronize_and_node_ids() {
    let mut parser = Parser::new("let = ???;\nlet ok = 1\n}\nreturn");

    assert_eq!(parser.alloc_id(), NodeId::new(0));
    assert_eq!(parser.alloc_id(), NodeId::new(1));
    assert_eq!(parser.next_node_id_raw(), 2);

    // Note: `???` produces '?' tokens, and `synchronize` skips until `;`.
    parser.bump(); // let
    parser.synchronize();
    assert_eq!(parser.current_kind(), TokenKind::Let);
    assert_eq!(parser.peek(1).kind, TokenKind::Identifier);

    // Test advance_and_synchronize guarantees progress even on a sync keyword.
    parser.advance_and_synchronize();
    assert_eq!(parser.current_kind(), TokenKind::CloseBrace);
}

#[test]
fn test_with_offset_and_lexer_error_propagation() {
    // Embedded expression slice starting at byte offset 10 with NodeId starting at 5.
    let mut parser = Parser::with_offset("a + @ b", 10, 5);
    assert_eq!(parser.alloc_id(), NodeId::new(5));

    // Lexer error on '@' was captured at collection time without halting token stream.
    assert_eq!(parser.errors().len(), 1);
    assert!(matches!(
        parser.errors()[0].kind(),
        ParseErrorKind::LexerError(_)
    ));

    let a = parser.bump();
    assert_eq!(a.span, Span::new(10, 11));
    assert_eq!(parser.slice(a.span), "a");
    assert_eq!(parser.bump().kind, TokenKind::Plus);
    let b = parser.bump();
    assert_eq!(parser.slice(b.span), "b");
    assert_eq!(b.span, Span::new(16, 17));
}

// =============================================================================
// Phase 2: Literal Decoding & Pratt Expression Parser Tests
// =============================================================================

#[test]
fn test_literal_decoding_all_kinds() {
    let hex = parse_expr_ok("0xFF_00");
    assert!(matches!(
        hex.kind,
        ExprKind::Literal(ref l) if matches!(&l.kind, LiteralKind::Integer(i) if i.value == 0xFF00 && i.radix == Radix::Hex)
    ));

    let oct = parse_expr_ok("0o755");
    assert!(matches!(
        oct.kind,
        ExprKind::Literal(ref l) if matches!(&l.kind, LiteralKind::Integer(i) if i.value == 0o755 && i.radix == Radix::Octal)
    ));

    let bin = parse_expr_ok("0b1010_0101");
    assert!(matches!(
        bin.kind,
        ExprKind::Literal(ref l) if matches!(&l.kind, LiteralKind::Integer(i) if i.value == 0b10100101 && i.radix == Radix::Binary)
    ));

    let flt = parse_expr_ok("3.14_15");
    assert!(matches!(
        flt.kind,
        ExprKind::Literal(ref l) if matches!(&l.kind, LiteralKind::Float(f) if (f.value - 3.1415).abs() < 1e-10)
    ));

    let big = parse_expr_ok("9007199254740991n");
    assert!(matches!(
        big.kind,
        ExprKind::Literal(ref l) if matches!(&l.kind, LiteralKind::BigInt(b) if b.raw == "9007199254740991n")
    ));

    let s = parse_expr_ok(r#""hi\n\u{3042}""#);
    assert!(matches!(
        s.kind,
        ExprKind::Literal(ref l) if matches!(&l.kind, LiteralKind::String(st) if st.value == "hi\nあ")
    ));

    let cs = parse_expr_ok(r#"c"hello\t""#);
    assert!(matches!(
        cs.kind,
        ExprKind::Literal(ref l) if matches!(&l.kind, LiteralKind::CString(c) if c.value == "hello\t")
    ));

    let ch = parse_expr_ok(r"'\u3042'");
    assert!(matches!(
        ch.kind,
        ExprKind::Literal(ref l) if matches!(&l.kind, LiteralKind::Char(c) if c.value == 'あ')
    ));

    let unit = parse_expr_ok("()");
    assert!(matches!(
        unit.kind,
        ExprKind::Literal(ref l) if l.kind == LiteralKind::Unit
    ));

    // Overflow beyond u64::MAX reports InvalidLiteral.
    let mut overflow_parser = Parser::new("99999999999999999999999");
    let err = overflow_parser.parse_expr().unwrap_err();
    assert!(matches!(err.kind(), ParseErrorKind::InvalidLiteral(_)));
}

#[test]
fn test_template_string_interpolation_and_spans() {
    let src = "`Hi ${name}, sum=${1 + 2}, nested=${`x=${y}`}`";
    let expr = parse_expr_ok(src);

    let ExprKind::TemplateString(parts) = expr.kind else {
        panic!("expected TemplateString, got {:?}", expr.kind);
    };
    assert_eq!(parts.len(), 6);
    assert_eq!(parts[0], TemplateStringPart::String("Hi ".to_string()));
    match &parts[1] {
        TemplateStringPart::Expr(inner) => {
            assert!(matches!(&inner.kind, ExprKind::Ident(id) if id.as_str() == "name"));
            assert_eq!(&src[inner.span.start..inner.span.end], "name");
        }
        other => panic!("expected Expr part, got {:?}", other),
    }
    assert_eq!(parts[2], TemplateStringPart::String(", sum=".to_string()));
    match &parts[3] {
        TemplateStringPart::Expr(inner) => {
            assert!(matches!(
                inner.kind,
                ExprKind::Binary {
                    op: BinaryOp::Add,
                    ..
                }
            ));
            assert_eq!(&src[inner.span.start..inner.span.end], "1 + 2");
        }
        other => panic!("expected Expr part, got {:?}", other),
    }
    assert_eq!(
        parts[4],
        TemplateStringPart::String(", nested=".to_string())
    );
    match &parts[5] {
        TemplateStringPart::Expr(inner) => {
            assert!(matches!(inner.kind, ExprKind::TemplateString(_)));
        }
        other => panic!("expected nested TemplateString, got {:?}", other),
    }
}

#[test]
fn test_pratt_precedence_and_associativity() {
    // 1. a + b * c ** d ** e  =>  a + (b * (c ** (d ** e)))
    let arith = parse_expr_ok("a + b * c ** d ** e");
    let ExprKind::Binary {
        op: BinaryOp::Add,
        right: mul,
        ..
    } = arith.kind
    else {
        panic!("expected Add at root");
    };
    let ExprKind::Binary {
        op: BinaryOp::Mul,
        right: pow1,
        ..
    } = mul.kind
    else {
        panic!("expected Mul on right of Add");
    };
    let ExprKind::Binary {
        op: BinaryOp::Pow,
        right: pow2,
        ..
    } = pow1.kind
    else {
        panic!("expected right-associative Pow");
    };
    assert!(matches!(
        pow2.kind,
        ExprKind::Binary {
            op: BinaryOp::Pow,
            ..
        }
    ));

    // 2. Right-associative assignment and ternary: a = b += c ? d : e ? f : g
    let assign = parse_expr_ok("a = b += c ? d : e ? f : g");
    let ExprKind::Assign {
        op: AssignOp::Assign,
        value: rhs_assign,
        ..
    } = assign.kind
    else {
        panic!("expected outer Assign");
    };
    let ExprKind::Assign {
        op: AssignOp::AddAssign,
        value: ternary,
        ..
    } = rhs_assign.kind
    else {
        panic!("expected inner AddAssign");
    };
    let ExprKind::Ternary { else_expr, .. } = ternary.kind else {
        panic!("expected Ternary");
    };
    assert!(matches!(else_expr.kind, ExprKind::Ternary { .. }));

    // 3. Prefix < Postfix, Cast < Prefix, Additive < Cast: -a as int + 1, *p++
    let cast_expr = parse_expr_ok("-a as int + 1");
    let ExprKind::Binary {
        op: BinaryOp::Add,
        left: cast_node,
        ..
    } = cast_expr.kind
    else {
        panic!("expected Add around Cast");
    };
    let ExprKind::Cast { expr: neg_node, ty } = cast_node.kind else {
        panic!("expected Cast");
    };
    assert_eq!(ty.kind, TypeKind::Predefined(PredefinedType::Int));
    assert!(matches!(
        neg_node.kind,
        ExprKind::UnaryPrefix {
            op: PrefixUnaryOp::Minus,
            ..
        }
    ));

    let deref_inc = parse_expr_ok("*p++");
    let ExprKind::UnaryPrefix {
        op: PrefixUnaryOp::Deref,
        target,
    } = deref_inc.kind
    else {
        panic!("expected Deref wrapping PostInc");
    };
    assert!(matches!(
        target.kind,
        ExprKind::UnaryPostfix {
            op: PostfixUnaryOp::PostInc,
            ..
        }
    ));

    // 4. Null-coalescing < LogicalOr < LogicalAnd, and TypeTest > Equality
    let logic = parse_expr_ok("a ?? b || c && d");
    assert!(matches!(
        logic.kind,
        ExprKind::Binary {
            op: BinaryOp::NullCoalescing,
            ..
        }
    ));

    let type_test = parse_expr_ok("x is int == true");
    let ExprKind::Binary {
        op: BinaryOp::Eq,
        left,
        ..
    } = type_test.kind
    else {
        panic!("expected Eq above TypeTest");
    };
    assert!(matches!(left.kind, ExprKind::TypeTest { .. }));

    // 5. Invalid assignment target produces diagnostic.
    let mut bad_assign = Parser::new("a + b = c");
    let _ = bad_assign.parse_expr().unwrap();
    assert_eq!(bad_assign.errors().len(), 1);
    assert_eq!(
        *bad_assign.errors()[0].kind(),
        ParseErrorKind::InvalidAssignmentTarget
    );
}

#[test]
fn test_postfix_chains_generics_and_new() {
    // Member, private member, optional chain, optional index, call, spread, non-null
    let chain = parse_expr_ok("obj.prop.#secret?.opt?.[0](1, ...rest)!");
    let ExprKind::UnaryPostfix {
        op: PostfixUnaryOp::NonNull,
        target: call,
    } = chain.kind
    else {
        panic!("expected NonNull");
    };
    let ExprKind::Call { callee, args, .. } = call.kind else {
        panic!("expected Call");
    };
    assert_eq!(args.len(), 2);
    assert!(!args[0].is_spread);
    assert!(args[1].is_spread);
    let ExprKind::Index {
        target: opt_mem,
        is_optional: true,
        ..
    } = callee.kind
    else {
        panic!("expected optional Index");
    };
    let ExprKind::Member {
        target: priv_mem,
        is_optional: true,
        ..
    } = opt_mem.kind
    else {
        panic!("expected optional Member");
    };
    assert!(matches!(
        priv_mem.kind,
        ExprKind::Member {
            property: MemberProperty::Private(_),
            is_optional: false,
            ..
        }
    ));

    // Generic call vs relational '<'
    let gen_call = parse_expr_ok("f<int, Array<string>>(1, 2)");
    let ExprKind::Call {
        type_arguments: Some(ta),
        args,
        ..
    } = gen_call.kind
    else {
        panic!("expected generic Call");
    };
    assert_eq!(ta.args.len(), 2);
    assert_eq!(args.len(), 2);

    let cmp = parse_expr_ok("f < intVal && b > (c)");
    assert!(matches!(
        cmp.kind,
        ExprKind::Binary {
            op: BinaryOp::LogicalAnd,
            ..
        }
    ));

    // Predefined type static member
    let from_cstr = parse_expr_ok("string.fromCString(ptr)");
    let ExprKind::Call { callee, .. } = from_cstr.kind else {
        panic!("expected Call on PredefinedTypeMember");
    };
    assert!(matches!(
        callee.kind,
        ExprKind::PredefinedTypeMember {
            ty: PredefinedType::String,
            ..
        }
    ));

    // New expression: args belong to `New`, not inner `Call`.
    let new_box = parse_expr_ok(r#"new Box<int>("Incolith")"#);
    let ExprKind::New {
        callee,
        type_arguments: Some(ta),
        args: Some(args),
    } = new_box.kind
    else {
        panic!("expected New with type args and args");
    };
    assert!(matches!(callee.kind, ExprKind::Ident(ref id) if id.as_str() == "Box"));
    assert_eq!(ta.args.len(), 1);
    assert_eq!(args.len(), 1);

    let new_bare = parse_expr_ok("new std.Vec");
    assert!(matches!(
        new_bare.kind,
        ExprKind::New {
            type_arguments: None,
            args: None,
            ..
        }
    ));
}

#[test]
fn test_composite_literals_struct_init_and_arrow_functions() {
    // Array literal with spread & trailing comma
    let arr = parse_expr_ok("[1, ...rest, 3,]");
    let ExprKind::Array(elems) = arr.kind else {
        panic!("expected Array");
    };
    assert_eq!(elems.len(), 3);
    assert!(elems[1].is_spread);

    // Object literal: ident key, string key, numeric key, computed key, spread, shorthand, method
    let obj = parse_expr_ok(
        r#"{ x: 10, "host": "localhost", 0: true, [k]: v, ...other, shorthand, async run(a: int): int { return a } }"#,
    );
    let ExprKind::Object(members) = obj.kind else {
        panic!("expected Object");
    };
    assert_eq!(members.len(), 7);
    assert!(matches!(
        members[0],
        ObjectMember::Property {
            name: PropertyName::Ident(_),
            ..
        }
    ));
    assert!(matches!(
        members[1],
        ObjectMember::Property {
            name: PropertyName::String(_),
            ..
        }
    ));
    assert!(matches!(
        members[2],
        ObjectMember::Property {
            name: PropertyName::Numeric(_),
            ..
        }
    ));
    assert!(matches!(
        members[3],
        ObjectMember::Property {
            name: PropertyName::Computed(_),
            ..
        }
    ));
    assert!(matches!(members[4], ObjectMember::Spread { .. }));
    assert!(matches!(members[5], ObjectMember::Shorthand { .. }));
    assert!(matches!(
        members[6],
        ObjectMember::Method(ref m) if m.is_async && m.name.as_str() == "run" && m.body.statements.len() == 1
    ));

    // Struct instantiation (plain, dotted, and generic)
    let st = parse_expr_ok(r#"std.Pair<int, string> { first: 1, second, ...base }"#);
    let ExprKind::StructInstantiation(si) = st.kind else {
        panic!("expected StructInstantiation");
    };
    let ta = si.type_arguments.as_ref().expect("type_arguments");
    assert_eq!(si.struct_name.to_string(), "std.Pair");
    assert_eq!(ta.args.len(), 2);
    assert_eq!(si.fields.len(), 3);
    assert!(matches!(
        si.fields[1],
        StructFieldInit::Field { value: None, .. }
    ));

    // Arrow functions & parenthesized vs sequence
    let arrow0 = parse_expr_ok("() => 1");
    assert!(matches!(
        arrow0.kind,
        ExprKind::ArrowFunction(ref af)
            if !af.is_async && af.params.params.is_empty() && matches!(af.body, ArrowBody::Expr(_))
    ));

    let arrow_block = parse_expr_ok("(): int => { return 1 }");
    assert!(matches!(
        arrow_block.kind,
        ExprKind::ArrowFunction(ref af)
            if af.return_type.is_some()
                && matches!(af.body, ArrowBody::Block(ref b) if b.statements.len() == 1)
    ));

    let arrow_single = parse_expr_ok("x => x * 2");
    assert!(matches!(
        arrow_single.kind,
        ExprKind::ArrowFunction(ref af) if af.params.params.len() == 1
    ));

    let arrow_typed = parse_expr_ok("(x: int, ...rest: int[]): int => x + 1");
    let ExprKind::ArrowFunction(af_typed) = arrow_typed.kind else {
        panic!("expected ArrowFunction");
    };
    assert_eq!(af_typed.params.params.len(), 1);
    assert!(matches!(
        af_typed.params.params[0].target,
        BindingTarget::Ident(_)
    ));
    assert!(af_typed.params.rest.is_some());

    let arrow_generic = parse_expr_ok("async <T>(x: T) => await x");
    assert!(matches!(
        arrow_generic.kind,
        ExprKind::ArrowFunction(ref af) if af.is_async && af.type_parameters.is_some()
    ));

    assert!(matches!(
        parse_expr_ok("(a + b)").kind,
        ExprKind::Parenthesized(_)
    ));
    assert!(matches!(
        parse_expr_ok("(a, b, c)").kind,
        ExprKind::Sequence(ref s) if s.len() == 3
    ));
}

#[test]
fn test_switch_unsafe_and_sizeof_expressions() {
    let sw = parse_expr_ok(r#"switch (res) { case Ok(let v) when v > 0 => v, default => 0 }"#);
    let ExprKind::Switch { arms, .. } = sw.kind else {
        panic!("expected Switch expression");
    };
    assert_eq!(arms.len(), 2);
    assert!(matches!(
        &arms[0],
        SwitchExprArm::Case {
            pattern,
            guard: Some(_),
            ..
        } if matches!(pattern.kind, PatternKind::Variant { .. })
    ));
    assert!(matches!(arms[1], SwitchExprArm::Default { .. }));

    let uns = parse_expr_ok("unsafe { *ptr }");
    assert!(matches!(
        uns.kind,
        ExprKind::Unsafe(ref b) if matches!(b.statements.first().map(|s| &s.kind), Some(StmtKind::Expr(_)))
    ));

    let sz_type = parse_expr_ok("sizeof(int)");
    assert!(matches!(
        sz_type.kind,
        ExprKind::Sizeof(SizeofTarget::Type(_))
    ));

    let sz_expr = parse_expr_ok("sizeof(x + 1)");
    assert!(matches!(
        sz_expr.kind,
        ExprKind::Sizeof(SizeofTarget::Expr(_))
    ));
}

#[test]
fn test_expression_newline_boundaries_and_continuations() {
    // 1. `foo\n{ ... }` must NOT parse `{ ... }` as struct instantiation.
    let mut p1 = Parser::new("foo\n{ 1 }");
    let e1 = p1.parse_expr().unwrap();
    assert!(matches!(e1.kind, ExprKind::Ident(_)));
    assert_eq!(p1.current_kind(), TokenKind::OpenBrace);

    // 2. `a\n(b)` and `a\n*ptr` must stop at `a` so next line starts a new statement.
    let mut p2 = Parser::new("a\n(b)");
    let e2 = p2.parse_expr().unwrap();
    assert!(matches!(e2.kind, ExprKind::Ident(_)));
    assert_eq!(p2.current_kind(), TokenKind::OpenParen);

    let mut p3 = Parser::new("a\n*ptr");
    let e3 = p3.parse_expr().unwrap();
    assert!(matches!(e3.kind, ExprKind::Ident(_)));
    assert_eq!(p3.current_kind(), TokenKind::Star);

    // 3. `a +\nb` and `arr\n.map(x => x)` and `(a\n + b)` MUST continue across newlines.
    let add_cont = parse_expr_ok("a +\nb");
    assert!(matches!(
        add_cont.kind,
        ExprKind::Binary {
            op: BinaryOp::Add,
            ..
        }
    ));

    let chain_cont = parse_expr_ok("arr\n  .map(x => x)\n  .filter(x => x > 0)");
    assert!(matches!(chain_cont.kind, ExprKind::Call { .. }));

    let paren_cont = parse_expr_ok("(a\n + b)");
    assert!(matches!(paren_cont.kind, ExprKind::Parenthesized(_)));
}

// =============================================================================
// Phase 3: Type, Generics, and Pattern Parser Tests
// =============================================================================

fn parse_type_ok(source: &str) -> Type {
    let mut parser = Parser::new(source);
    let ty = parser.parse_type().expect("type should parse");
    assert!(
        parser.errors().is_empty(),
        "unexpected parse errors for type `{}`: {:?}",
        source,
        parser.errors()
    );
    assert!(
        parser.is_eof(),
        "expected EOF after type `{}`, found {:?}",
        source,
        parser.current()
    );
    ty
}

fn parse_pattern_ok(source: &str) -> Pattern {
    let mut parser = Parser::new(source);
    let pat = parser.parse_pattern().expect("pattern should parse");
    assert!(
        parser.errors().is_empty(),
        "unexpected parse errors for pattern `{}`: {:?}",
        source,
        parser.errors()
    );
    assert!(
        parser.is_eof(),
        "expected EOF after pattern `{}`, found {:?}",
        source,
        parser.current()
    );
    pat
}

fn parse_binding_ok(source: &str) -> BindingTarget {
    let mut parser = Parser::new(source);
    let target = parser
        .parse_binding_target()
        .expect("binding target should parse");
    assert!(
        parser.errors().is_empty(),
        "unexpected parse errors for binding `{}`: {:?}",
        source,
        parser.errors()
    );
    assert!(
        parser.is_eof(),
        "expected EOF after binding `{}`, found {:?}",
        source,
        parser.current()
    );
    target
}

#[test]
fn test_pointer_reference_array_optional_and_tuple_types() {
    // *const int[]?  =>  Pointer { is_const: true, elem: Optional(DynamicArray(Int)) }
    let ptr_ty = parse_type_ok("*const int[]?");
    let TypeKind::Pointer {
        is_const: true,
        elem: opt_ty,
    } = ptr_ty.kind
    else {
        panic!("expected const Pointer, got {:?}", ptr_ty.kind);
    };
    let TypeKind::Optional(arr_ty) = opt_ty.kind else {
        panic!("expected Optional");
    };
    assert!(matches!(
        arr_ty.kind,
        TypeKind::DynamicArray(ref inner) if inner.kind == TypeKind::Predefined(PredefinedType::Int)
    ));

    // &int and &const string
    assert!(matches!(
        parse_type_ok("&int").kind,
        TypeKind::ReferenceType {
            is_const: false,
            ..
        }
    ));
    assert!(matches!(
        parse_type_ok("&const string").kind,
        TypeKind::ReferenceType { is_const: true, .. }
    ));

    // (*int)[]  =>  DynamicArray(Parenthesized(Pointer(Int)))
    let arr_of_ptr = parse_type_ok("(*int)[]");
    let TypeKind::DynamicArray(paren_ptr) = arr_of_ptr.kind else {
        panic!("expected DynamicArray");
    };
    assert!(matches!(paren_ptr.kind, TypeKind::Parenthesized(_)));

    // Fixed arrays: literal size & expression size
    let fixed_lit = parse_type_ok("int[16]");
    assert!(matches!(
        fixed_lit.kind,
        TypeKind::FixedArray {
            size: ArraySize::Literal(16),
            ..
        }
    ));

    let fixed_expr = parse_type_ok("double[SIZE + 1]");
    assert!(matches!(
        fixed_expr.kind,
        TypeKind::FixedArray {
            size: ArraySize::Expr(_),
            ..
        }
    ));

    // Tuple type including `this`
    let tuple_ty = parse_type_ok("[int, string, this]");
    let TypeKind::Tuple(elems) = tuple_ty.kind else {
        panic!("expected Tuple");
    };
    assert_eq!(elems.len(), 3);
    assert_eq!(elems[2].kind, TypeKind::This);
}

#[test]
fn test_anonymous_struct_types() {
    // Comma-separated with readonly, optional fields, and method signature
    let anon1 = parse_type_ok("{ readonly x: string, y?: int, onClick(x: int, y: int): void }");
    let TypeKind::AnonymousStruct(members1) = anon1.kind else {
        panic!("expected AnonymousStruct");
    };
    assert_eq!(members1.len(), 3);
    assert!(matches!(
        &members1[0],
        AnonymousStructMember::Field(f) if f.is_readonly && !f.is_optional
    ));
    assert!(matches!(
        &members1[1],
        AnonymousStructMember::Field(f) if !f.is_readonly && f.is_optional
    ));
    assert!(matches!(
        &members1[2],
        AnonymousStructMember::Method(m) if m.name.as_str() == "onClick" && m.params.params.len() == 2
    ));

    // Semicolon and newline-separated fields and generic optional method
    let anon2 = parse_type_ok("{\n a: int;\n b: bool\n compute?<T>(v: T): T\n}");
    let TypeKind::AnonymousStruct(members2) = anon2.kind else {
        panic!("expected AnonymousStruct");
    };
    assert_eq!(members2.len(), 3);
    assert!(matches!(
        &members2[2],
        AnonymousStructMember::Method(m) if m.is_optional && m.type_parameters.is_some()
    ));
}

#[test]
fn test_function_types_and_nested_generics() {
    // 1. Zero-param function type
    let fn0 = parse_type_ok("() => void");
    assert!(matches!(
        fn0.kind,
        TypeKind::Function(ref f) if f.params.is_empty() && f.type_parameters.is_none()
    ));

    // 2. Unnamed parameter types
    let fn_unnamed = parse_type_ok("(int, string) => bool");
    let TypeKind::Function(f_unnamed) = fn_unnamed.kind else {
        panic!("expected Function type");
    };
    assert_eq!(f_unnamed.params.len(), 2);
    assert!(f_unnamed.params[0].name.is_none());
    assert!(f_unnamed.params[1].name.is_none());

    // 3. Named, readonly, optional, rest params + type predicate return
    let fn_pred = parse_type_ok("(readonly x?: int, ...rest: string[]) => val is string");
    let TypeKind::Function(f_pred) = fn_pred.kind else {
        panic!("expected Function type");
    };
    assert_eq!(f_pred.params.len(), 2);
    assert!(f_pred.params[0].is_readonly);
    assert!(f_pred.params[0].is_optional);
    assert_eq!(
        f_pred.params[0].name.as_ref().map(|i| i.as_str()),
        Some("x")
    );
    assert!(f_pred.params[1].is_rest);
    assert!(matches!(*f_pred.return_type, ReturnType::Predicate(_)));

    // 4. Generic function type with constraint and default
    let fn_gen = parse_type_ok("<T extends Object = int>(x: T) => T");
    let TypeKind::Function(f_gen) = fn_gen.kind else {
        panic!("expected generic Function type");
    };
    let tp = f_gen.type_parameters.expect("type parameters");
    assert_eq!(tp.params.len(), 1);
    assert!(tp.params[0].constraint.is_some());
    assert!(tp.params[0].default.is_some());

    // 5. Optional parenthesized function type
    let opt_fn = parse_type_ok("((int) => void)?");
    assert!(matches!(opt_fn.kind, TypeKind::Optional(_)));

    // 6. Nested generics with `>>>` splitting
    let nested = parse_type_ok("std.collections.Map<string, Array<Box<int>>>");
    let TypeKind::Reference(outer_ref) = nested.kind else {
        panic!("expected TypeReference");
    };
    assert_eq!(outer_ref.name.to_string(), "std.collections.Map");
    let outer_args = outer_ref.type_arguments.expect("outer type args");
    assert_eq!(outer_args.args.len(), 2);
    assert!(matches!(outer_args.args[1].kind, TypeKind::Reference(_)));
}

#[test]
fn test_patterns_and_binding_targets() {
    // Wildcard, signed numeric literal, string literal, var patterns
    assert_eq!(parse_pattern_ok("_").kind, PatternKind::Wildcard);

    let signed = parse_pattern_ok("-42");
    assert!(matches!(
        signed.kind,
        PatternKind::Literal(ref lp) if lp.sign == Some(LiteralSign::Minus)
    ));

    let const_var = parse_pattern_ok("const item");
    assert!(matches!(
        const_var.kind,
        PatternKind::Var {
            modifier: Some(VarModifier::Const),
            ref name
        } if name.as_str() == "item"
    ));

    // Struct pattern: Point { x: 0, y: let y, z, const w, ... }
    let struct_pat = parse_pattern_ok("Point { x: 0, y: let y, z, const w, ... }");
    let PatternKind::Struct {
        struct_name,
        fields,
    } = struct_pat.kind
    else {
        panic!("expected Struct pattern");
    };
    assert_eq!(struct_name.to_string(), "Point");
    assert_eq!(fields.len(), 5);
    assert!(matches!(fields[0], StructFieldPattern::Field { .. }));
    assert!(matches!(
        fields[1],
        StructFieldPattern::Field {
            pattern: Pattern {
                kind: PatternKind::Var {
                    modifier: Some(VarModifier::Let),
                    ..
                },
                ..
            },
            ..
        }
    ));
    assert!(matches!(
        fields[2],
        StructFieldPattern::Binding { modifier: None, .. }
    ));
    assert!(matches!(
        fields[3],
        StructFieldPattern::Binding {
            modifier: Some(VarModifier::Const),
            ..
        }
    ));
    assert!(matches!(fields[4], StructFieldPattern::Rest(_)));

    // Variant patterns: qualified unit variant and payload variant
    let unit_variant = parse_pattern_ok("FileError.NotFound");
    assert!(matches!(
        unit_variant.kind,
        PatternKind::Variant {
            ref variant_name,
            ref payload
        } if variant_name.to_string() == "FileError.NotFound" && payload.is_empty()
    ));

    let payload_variant = parse_pattern_ok("Option.Some(let val)");
    assert!(matches!(
        payload_variant.kind,
        PatternKind::Variant {
            ref variant_name,
            ref payload
        } if variant_name.to_string() == "Option.Some" && payload.len() == 1
    ));

    // Tuple pattern with nesting and rest
    let tuple_pat = parse_pattern_ok("[head, [a, -2], ...tail]");
    let PatternKind::Tuple(elems) = tuple_pat.kind else {
        panic!("expected Tuple pattern");
    };
    assert_eq!(elems.len(), 3);
    assert!(!elems[0].is_rest);
    assert!(matches!(elems[1].pattern.kind, PatternKind::Tuple(_)));
    assert!(elems[2].is_rest);

    // Object pattern in Pattern (value/nested pattern matching) and BindingTarget (destructuring)
    let obj_pat = parse_pattern_ok("{ x: 0, y: [a, b], let z, ...rest }");
    let PatternKind::Object(props) = obj_pat.kind else {
        panic!("expected Object pattern");
    };
    assert_eq!(props.len(), 4);
    assert!(matches!(
        props[0],
        ObjectMatchProp::Field {
            pattern: Pattern {
                kind: PatternKind::Literal(_),
                ..
            },
            ..
        }
    ));
    assert!(matches!(
        props[1],
        ObjectMatchProp::Field {
            pattern: Pattern {
                kind: PatternKind::Tuple(_),
                ..
            },
            ..
        }
    ));
    assert!(matches!(
        props[2],
        ObjectMatchProp::Binding {
            modifier: Some(VarModifier::Let),
            ..
        }
    ));
    assert!(matches!(
        props[3],
        ObjectMatchProp::Rest {
            target: Some(_),
            ..
        }
    ));

    // BindingTarget tuple & nested object destructuring
    let bt = parse_binding_ok("[first, { a, b: renamed = 10 }, ...others]");
    assert!(matches!(
        bt,
        BindingTarget::Tuple { ref elements, .. } if elements.len() == 3
    ));
}

// =============================================================================
// Phase 4: Statement & Control-Flow Parser Tests
// =============================================================================

fn parse_stmt_ok(source: &str) -> Stmt {
    let mut parser = Parser::new(source);
    let stmt = parser.parse_stmt().expect("statement should parse");
    assert!(
        parser.errors().is_empty(),
        "unexpected parse errors for stmt `{}`: {:?}",
        source,
        parser.errors()
    );
    assert!(
        parser.is_eof(),
        "expected EOF after stmt `{}`, found {:?}",
        source,
        parser.current()
    );
    stmt
}

fn parse_block_ok(source: &str) -> Block {
    let mut parser = Parser::new(source);
    let block = parser.parse_block().expect("block should parse");
    assert!(
        parser.errors().is_empty(),
        "unexpected parse errors for block `{}`: {:?}",
        source,
        parser.errors()
    );
    assert!(
        parser.is_eof(),
        "expected EOF after block `{}`, found {:?}",
        source,
        parser.current()
    );
    block
}

#[test]
fn test_variable_and_using_statements() {
    let block = parse_block_ok(
        "{\n let x: int = 10, y = 20\n let uninit\n const [a, b] = tuple; const { k, v: renamed } = obj\n using db: SafeDb = openDb(\"test.db\")\n}",
    );
    assert_eq!(block.statements.len(), 5);

    assert!(matches!(
        &block.statements[0].kind,
        StmtKind::Variable(v) if v.modifier == VarModifier::Let && v.declarations.len() == 2
    ));
    assert!(matches!(
        &block.statements[1].kind,
        StmtKind::Variable(v) if v.declarations[0].init.is_none()
    ));
    assert!(matches!(
        &block.statements[2].kind,
        StmtKind::Variable(v) if v.modifier == VarModifier::Const && matches!(v.declarations[0].target, BindingTarget::Tuple { .. })
    ));
    assert!(matches!(
        &block.statements[3].kind,
        StmtKind::Variable(v) if v.modifier == VarModifier::Const && matches!(v.declarations[0].target, BindingTarget::Object { .. })
    ));
    assert!(matches!(
        &block.statements[4].kind,
        StmtKind::Using(u) if u.name.as_str() == "db" && u.ty.is_some()
    ));

    // `const` without initializer emits MissingInitializer while returning partial VariableStmt.
    let mut missing_const = Parser::new("const bad");
    let stmt = missing_const.parse_stmt().unwrap();
    assert!(matches!(stmt.kind, StmtKind::Variable(_)));
    assert_eq!(missing_const.errors().len(), 1);
    assert_eq!(
        *missing_const.errors()[0].kind(),
        ParseErrorKind::MissingInitializer
    );
}

#[test]
fn test_if_dangling_else_while_and_do_while() {
    // Dangling else binds to the innermost `if`.
    let nested_if = parse_stmt_ok("if (a) if (b) x = 1 else x = 2");
    let StmtKind::If(outer) = nested_if.kind else {
        panic!("expected outer If");
    };
    assert!(outer.else_branch.is_none());
    let StmtKind::If(inner) = outer.then_branch.kind else {
        panic!("expected inner If");
    };
    assert!(inner.else_branch.is_some());

    let while_stmt = parse_stmt_ok("while (cond) { work() }");
    assert!(matches!(while_stmt.kind, StmtKind::While(_)));

    let do_while = parse_stmt_ok("do { x += 1 } while (x < 10)");
    assert!(matches!(do_while.kind, StmtKind::DoWhile(_)));

    let braceless_do = parse_stmt_ok("do x += 1 while (x < 10)");
    assert!(matches!(braceless_do.kind, StmtKind::DoWhile(_)));

    // Outside `if`, `else` on the same line still triggers ExpectedEos.
    let mut bad_else = Parser::new("x = 1 else");
    let _ = bad_else.parse_stmt().unwrap();
    assert_eq!(bad_else.errors().len(), 1);
    assert_eq!(
        *bad_else.errors()[0].kind(),
        ParseErrorKind::ExpectedEos {
            found: TokenKind::Else
        }
    );
}

#[test]
fn test_for_standard_and_iteration_statements() {
    let std_for = parse_stmt_ok("for (let i = 0; i < 10; i += 1) { sum += i }");
    assert!(matches!(
        std_for.kind,
        StmtKind::For(ref f) if matches!(
            **f,
            ForStmt::Standard {
                init: Some(ForInit::Let(_)),
                test: Some(_),
                update: Some(_),
                ..
            }
        )
    ));

    let empty_for = parse_stmt_ok("for (;;) { break }");
    assert!(matches!(
        empty_for.kind,
        StmtKind::For(ref f) if matches!(
            **f,
            ForStmt::Standard {
                init: None,
                test: None,
                update: None,
                ..
            }
        )
    ));

    let for_of = parse_stmt_ok("for (const [k, v] of pairs) { usePair(k, v) }");
    assert!(matches!(
        for_of.kind,
        StmtKind::For(ref f) if matches!(
            **f,
            ForStmt::Iteration {
                modifier: VarModifier::Const,
                target: BindingTarget::Tuple { .. },
                kind: ForIterationKind::Of,
                ..
            }
        )
    ));

    let for_in = parse_stmt_ok("for (let key in dict) { println(key) }");
    assert!(matches!(
        for_in.kind,
        StmtKind::For(ref f) if matches!(
            **f,
            ForStmt::Iteration {
                modifier: VarModifier::Let,
                kind: ForIterationKind::In,
                ..
            }
        )
    ));
}

#[test]
fn test_switch_statement_with_patterns_and_guards() {
    let sw = parse_stmt_ok(
        "switch (pt) {\n  case Point { x: 0, y: 0 }:\n    println(\"origin\")\n  case Point { x: 0, y: let y } when y > 0:\n    println(y)\n  case _:\n  default:\n    break\n}",
    );
    let StmtKind::Switch(s) = sw.kind else {
        panic!("expected Switch statement");
    };
    assert_eq!(s.cases.len(), 4);
    assert!(matches!(
        &s.cases[0],
        SwitchCase::Case {
            guard: None,
            body,
            ..
        } if body.len() == 1
    ));
    assert!(matches!(
        &s.cases[1],
        SwitchCase::Case {
            guard: Some(_),
            body,
            ..
        } if body.len() == 1
    ));
    assert!(matches!(
        &s.cases[2],
        SwitchCase::Case { body, .. } if body.is_empty()
    ));
    assert!(matches!(&s.cases[3], SwitchCase::Default { body, .. } if body.len() == 1));
}

#[test]
fn test_jump_defer_unsafe_labeled_newlines_and_recovery() {
    // 1. Newline after `return` / `break` splits into separate statements.
    let block = parse_block_ok(
        "{\n  return\n  x + 1\n  break\n  nextStmt\n  outer: for (let i = 0; i < 3; i += 1) { continue outer }\n  defer unsafe { free(p) }\n  debugger;\n  ;\n  async (x) => await x\n}",
    );
    assert_eq!(block.statements.len(), 9);
    assert!(matches!(
        block.statements[0].kind,
        StmtKind::Return(ref r) if r.value.is_none()
    ));
    assert!(matches!(block.statements[1].kind, StmtKind::Expr(_)));
    assert!(matches!(
        block.statements[2].kind,
        StmtKind::Break(ref b) if b.label.is_none()
    ));
    assert!(matches!(block.statements[3].kind, StmtKind::Expr(_)));
    assert!(matches!(
        block.statements[4].kind,
        StmtKind::Labeled(ref l) if l.label.as_str() == "outer"
    ));
    assert!(matches!(
        block.statements[5].kind,
        StmtKind::Defer(ref d) if matches!(d.statement.kind, StmtKind::Unsafe(_))
    ));
    assert_eq!(block.statements[6].kind, StmtKind::Debugger);
    assert_eq!(block.statements[7].kind, StmtKind::Empty);
    assert!(matches!(
        block.statements[8].kind,
        StmtKind::Expr(Expr {
            kind: ExprKind::ArrowFunction(ref af),
            ..
        }) if af.is_async
    ));

    // 2. Error recovery inside block continues parsing subsequent valid statements.
    let mut bad_block = Parser::new("{\n  let = 123\n  let ok = 42\n}");
    let recovered = bad_block.parse_block().unwrap();
    assert!(!bad_block.errors().is_empty());
    assert_eq!(recovered.statements.len(), 2);
    assert_eq!(recovered.statements[0].kind, StmtKind::Error);
    assert!(matches!(
        recovered.statements[1].kind,
        StmtKind::Variable(_)
    ));
}

// =============================================================================
// Phase 5 & 6: Declarations, Attributes, C-FFI, Modules & Integration Tests
// =============================================================================

fn parse_program_ok(source: &str) -> ParseOutput {
    let out = parse(source);
    assert!(
        !out.has_errors(),
        "unexpected parse errors in program:\n{}\nerrors: {:?}",
        source,
        out.errors
    );
    out
}

#[test]
fn test_import_and_export_statements() {
    let out = parse_program_ok(
        r#"
import { Foo, Bar as Baz, } from "./mod"
import * as Math from "./math"
import DefaultItem from "./item"
import Item, { Sub as Alias } from "./combo"
import "./side_effect"

export { Foo, Bar as OutBar } from "./reexport"
export default (x: int) => x * 2
#[export_name = "MyLib_Multiply"]
export extern "C" function multiply(a: double, b: double): double {
    return a * b
}
"#,
    );

    assert_eq!(out.program.elements.len(), 8);
    assert!(matches!(
        &out.program.elements[0],
        SourceElement::Import(i) if matches!(i.clause, Some(ImportClause::Named(ref specs)) if specs.len() == 2)
    ));
    assert!(matches!(
        &out.program.elements[1],
        SourceElement::Import(i) if matches!(i.clause, Some(ImportClause::Namespace(ref id)) if id.as_str() == "Math")
    ));
    assert!(matches!(
        &out.program.elements[2],
        SourceElement::Import(i) if matches!(i.clause, Some(ImportClause::Default { ref named, .. }) if named.is_empty())
    ));
    assert!(matches!(
        &out.program.elements[3],
        SourceElement::Import(i) if matches!(i.clause, Some(ImportClause::Default { ref named, .. }) if named.len() == 1)
    ));
    assert!(matches!(
        &out.program.elements[4],
        SourceElement::Import(i) if i.clause.is_none()
    ));
    assert!(matches!(
        &out.program.elements[5],
        SourceElement::Export(e) if matches!(e.kind, ExportKind::Named { source: Some(_), .. })
    ));
    assert!(matches!(
        &out.program.elements[6],
        SourceElement::Export(e) if matches!(e.kind, ExportKind::Default(_))
    ));
    assert!(matches!(
        &out.program.elements[7],
        SourceElement::Export(e) if e.attributes.len() == 1 && matches!(e.kind, ExportKind::Decl(_))
    ));
}

#[test]
fn test_function_struct_class_and_interface_declarations() {
    let out = parse_program_ok(
        r#"
async function fetch<T extends Comparable>(a: T, ...rest: T[]): Promise<T> {
    function localHelper(x: int): int { return x + 1 }
    return a
}

function forwardDecl(x: int): void

#[repr(C)]
#[repr(align(16))]
struct Vector2<T> {
    public readonly x: T
    private static count: int = 0
    constructor(x: T) {
        this.x = x
    }
    public length(): double {
        return 0.0
    }
}

class AdminUser extends User implements Disposable, Serializable {
    private #token: string
    get token(): string { return this.#token }
    set #token(v: string) { this.#token = v }
    get(): int { return 1 }
    constructor(id: ulong) {
        super(id)
    }
}

interface Collection<T> extends Iterable<T> {
    readonly count: int
    [key: string]: T
    clear?(): void
}
"#,
    );

    assert_eq!(out.program.elements.len(), 5);

    // Function with nested local function declaration inside block
    let SourceElement::Decl(fn_decl) = &out.program.elements[0] else {
        panic!("expected Decl");
    };
    let DeclKind::Function(f) = &fn_decl.kind else {
        panic!("expected Function");
    };
    assert!(f.is_async);
    assert!(f.type_parameters.is_some());
    assert!(f.params.rest.is_some());
    let body = f.body.as_ref().expect("function body");
    assert!(matches!(body.statements[0].kind, StmtKind::Decl(_)));

    // Bodyless function declaration
    assert!(matches!(
        &out.program.elements[1],
        SourceElement::Decl(d) if matches!(d.kind, DeclKind::Function(ref fd) if fd.body.is_none())
    ));

    // Struct with attributes, fields, constructor, method
    let SourceElement::Decl(st_decl) = &out.program.elements[2] else {
        panic!("expected Decl");
    };
    let DeclKind::Struct(st) = &st_decl.kind else {
        panic!("expected Struct");
    };
    assert_eq!(st.attributes.len(), 2);
    assert!(matches!(st.attributes[0].input, AttributeInput::Args(_)));
    assert_eq!(st.members.len(), 4);
    assert!(matches!(st.members[0], StructMember::Field(_)));
    assert!(matches!(st.members[1], StructMember::Field(ref f) if f.is_static));
    assert!(matches!(st.members[2], StructMember::Constructor(_)));
    assert!(matches!(st.members[3], StructMember::Method(_)));

    // Class with private `#token`, `get`/`set` accessors, AND regular `get()` method
    let SourceElement::Decl(cls_decl) = &out.program.elements[3] else {
        panic!("expected Decl");
    };
    let DeclKind::Class(cls) = &cls_decl.kind else {
        panic!("expected Class");
    };
    assert!(cls.extends.is_some());
    assert_eq!(cls.implements.len(), 2);
    assert_eq!(cls.members.len(), 5);
    assert!(matches!(
        &cls.members[0],
        ClassMember::Field(f) if matches!(f.name, ClassElementName::Private(_))
    ));
    assert!(matches!(
        &cls.members[1],
        ClassMember::GetterSetter(gs) if gs.kind == AccessorKind::Get
    ));
    assert!(matches!(
        &cls.members[2],
        ClassMember::GetterSetter(gs) if gs.kind == AccessorKind::Set && matches!(gs.name, ClassElementName::Private(_))
    ));
    assert!(matches!(
        &cls.members[3],
        ClassMember::Method(m) if matches!(m.name, ClassElementName::Ident(ref id) if id.as_str() == "get")
    ));

    // Interface
    let SourceElement::Decl(if_decl) = &out.program.elements[4] else {
        panic!("expected Decl");
    };
    let DeclKind::Interface(iface) = &if_decl.kind else {
        panic!("expected Interface");
    };
    assert_eq!(iface.extends.len(), 1);
    assert_eq!(iface.members.len(), 3);
    assert!(matches!(iface.members[0], InterfaceMember::Property(_)));
    assert!(matches!(iface.members[1], InterfaceMember::Index(_)));
    assert!(matches!(iface.members[2], InterfaceMember::Method(ref m) if m.is_optional));
}

#[test]
fn test_enum_type_alias_and_ffi_declarations() {
    let out = parse_program_ok(
        r#"
enum WebEvent<T> {
    PageLoad,
    KeyPress(char),
    Click(x: int, y: int),
    Message(string),
    Custom(T),
}

enum Flags : uint {
    Read = 1,
    Write = 2,
}

type Handler<T = int> = (event: T) => void

#[link(name = "sqlite3")]
extern "C" {
    #[link_name = "sqlite3_open"]
    function sqliteOpen(filename: *const ubyte, ppDb: *rawptr): int
    function printf(fmt: *const ubyte, ...): int
    let errno: int
    const stdout: rawptr
}

export extern "C" function incolith_sum_ints(count: int, ...args: VaList): int {
    return count
}

extern "C" function puts(s: *const ubyte): int
"#,
    );

    assert_eq!(out.program.elements.len(), 6);

    // Enum ADT with unnamed and named payloads
    let SourceElement::Decl(e1_decl) = &out.program.elements[0] else {
        panic!("expected Decl");
    };
    let DeclKind::Enum(e1) = &e1_decl.kind else {
        panic!("expected Enum");
    };
    assert_eq!(e1.variants.len(), 5);
    assert!(matches!(
        &e1.variants[0],
        EnumVariant::Value { value: None, .. }
    ));
    assert!(matches!(
        &e1.variants[1],
        EnumVariant::Tuple { payload, .. } if payload.len() == 1 && payload[0].name.is_none()
    ));
    assert!(matches!(
        &e1.variants[2],
        EnumVariant::Tuple { payload, .. } if payload.len() == 2 && payload[0].name.is_some()
    ));
    assert!(matches!(
        &e1.variants[4],
        EnumVariant::Tuple { payload, .. } if payload.len() == 1 && payload[0].name.is_none()
    ));

    // Tag-typed numeric enum
    assert!(matches!(
        &out.program.elements[1],
        SourceElement::Decl(d) if matches!(d.kind, DeclKind::Enum(ref e) if e.tag_type == Some(PredefinedType::Uint))
    ));

    // Type alias
    assert!(matches!(
        &out.program.elements[2],
        SourceElement::Decl(d) if matches!(d.kind, DeclKind::TypeAlias(_))
    ));

    // Extern block with variadic `...` and variables
    let SourceElement::Decl(ext_blk_decl) = &out.program.elements[3] else {
        panic!("expected Decl");
    };
    let DeclKind::ExternBlock(blk) = &ext_blk_decl.kind else {
        panic!("expected ExternBlock");
    };
    assert_eq!(blk.abi.value, "C");
    assert_eq!(blk.members.len(), 4);
    assert!(matches!(
        &blk.members[1],
        ExternMember::Function(f) if f.params.is_variadic && f.params.rest.is_none()
    ));
    assert!(matches!(
        &blk.members[2],
        ExternMember::Variable(v) if !v.is_const
    ));
    assert!(matches!(
        &blk.members[3],
        ExternMember::Variable(v) if v.is_const
    ));

    // Exported extern function with `...args: VaList`
    let SourceElement::Export(exp) = &out.program.elements[4] else {
        panic!("expected Export");
    };
    assert!(matches!(
        &exp.kind,
        ExportKind::Decl(d) if matches!(
            d.kind,
            DeclKind::SingleExtern(ref se) if !se.params.is_variadic && se.params.rest.is_some() && se.body.is_some()
        )
    ));

    // Bodyless single extern declaration
    assert!(matches!(
        &out.program.elements[5],
        SourceElement::Decl(d) if matches!(d.kind, DeclKind::SingleExtern(ref se) if se.body.is_none())
    ));
}

#[test]
fn test_end_to_end_incolith_showcase_and_recovery() {
    let showcase = r#"
import { println } from "std/io"

struct Point {
    x: double
    y: double
}

export function main(): int {
    const origin = Point { x: 0.0, y: 0.0 }
    let config = { "host": "localhost", "port": "8080" }
    let host: string = config.host ?? "127.0.0.1"
    let label = `Host=${host}, X=${origin.x}`

    let nums: int[] = [1, 2, 3]
    let doubled = nums.map((x) => x * 2)

    let status = switch (doubled[0]) {
        case 2 => "ok",
        default => "other",
    }

    println(`${label}: ${status}`)
    return 0
}
"#;
    let out = parse_program_ok(showcase);
    assert_eq!(out.program.elements.len(), 3);

    // Top-level `parse_expr` helper checks trailing tokens.
    let (expr, errs) = parse_expr("1 + 2 * 3");
    assert!(errs.is_empty());
    assert!(matches!(expr.kind, ExprKind::Binary { .. }));

    let (_, trailing_errs) = parse_expr("1 + 2 foo");
    assert_eq!(trailing_errs.len(), 1);

    // Top-level recovery across stray `}` and broken declaration preserves later functions.
    let broken = "}\nfunction broken( {\n}\nfunction recovered(): int {\n    return 42\n}\n";
    let res = parse(broken);
    assert!(res.has_errors());
    assert!(res.program.elements.iter().any(|el| matches!(
        el,
        SourceElement::Decl(d) if matches!(d.kind, DeclKind::Function(ref f) if f.name.as_str() == "recovered")
    )));
}

#[test]
fn test_recursion_depth_limit_prevents_stack_overflow() {
    use incolith_parse::MAX_RECURSION_DEPTH;

    assert_eq!(MAX_RECURSION_DEPTH, 128);

    // 1. Exactly MAX_RECURSION_DEPTH total nesting (126 blocks + 1 stmt + 1 expr = 128) and prefix chains succeed.
    let ok_blocks = format!(
        "{}1{}",
        "{".repeat(MAX_RECURSION_DEPTH - 2),
        "}".repeat(MAX_RECURSION_DEPTH - 2)
    );
    let ok_block_res = parse(&ok_blocks);
    assert!(
        !ok_block_res.has_errors(),
        "128-deep block+stmt+expr should succeed, got {:?}",
        ok_block_res.errors
    );

    let ok_expr = format!("{}1", "- ".repeat(MAX_RECURSION_DEPTH - 2));
    let (expr_node, expr_errs) = parse_expr(&ok_expr);
    assert!(
        expr_errs.is_empty(),
        "128-deep expression should succeed, got {:?}",
        expr_errs
    );
    assert!(matches!(expr_node.kind, ExprKind::UnaryPrefix { .. }));

    // 2. Exceeding MAX_RECURSION_DEPTH reports RecursionLimitExceeded without crashing.
    let over_blocks = format!(
        "{}1{}",
        "{".repeat(MAX_RECURSION_DEPTH + 10),
        "}".repeat(MAX_RECURSION_DEPTH + 10)
    );
    let block_res = parse(&over_blocks);
    assert!(block_res
        .errors
        .iter()
        .any(|e| *e.kind() == ParseErrorKind::RecursionLimitExceeded));

    let over_expr = format!("{}1", "- ".repeat(MAX_RECURSION_DEPTH + 10));
    let (_, over_expr_errs) = parse_expr(&over_expr);
    assert!(over_expr_errs
        .iter()
        .any(|e| *e.kind() == ParseErrorKind::RecursionLimitExceeded));

    let over_arrays = format!(
        "{}1{}",
        "[".repeat(MAX_RECURSION_DEPTH + 10),
        "]".repeat(MAX_RECURSION_DEPTH + 10)
    );
    let (_, over_arr_errs) = parse_expr(&over_arrays);
    assert!(over_arr_errs
        .iter()
        .any(|e| *e.kind() == ParseErrorKind::RecursionLimitExceeded));

    let over_parens = format!(
        "{}1{}",
        "(".repeat(MAX_RECURSION_DEPTH + 10),
        ")".repeat(MAX_RECURSION_DEPTH + 10)
    );
    let (_, over_paren_errs) = parse_expr(&over_parens);
    assert!(over_paren_errs
        .iter()
        .any(|e| *e.kind() == ParseErrorKind::RecursionLimitExceeded));

    let over_ptr_type = format!("{}int", "* ".repeat(MAX_RECURSION_DEPTH + 10));
    let mut ty_parser = Parser::new(&over_ptr_type);
    let ty_err = ty_parser.parse_type().unwrap_err();
    assert_eq!(*ty_err.kind(), ParseErrorKind::RecursionLimitExceeded);

    let over_pattern = format!(
        "{}x{}",
        "[".repeat(MAX_RECURSION_DEPTH + 10),
        "]".repeat(MAX_RECURSION_DEPTH + 10)
    );
    let mut pat_parser = Parser::new(&over_pattern);
    let pat_err = pat_parser.parse_pattern().unwrap_err();
    assert_eq!(*pat_err.kind(), ParseErrorKind::RecursionLimitExceeded);

    let over_interp_expr = format!(
        "`${{{}1{}}}`",
        "[".repeat(MAX_RECURSION_DEPTH + 10),
        "]".repeat(MAX_RECURSION_DEPTH + 10)
    );
    let (_, over_interp_errs) = parse_expr(&over_interp_expr);
    assert!(over_interp_errs
        .iter()
        .any(|e| *e.kind() == ParseErrorKind::RecursionLimitExceeded));
}

#[test]
fn test_parse_options_custom_recursion_depth() {
    use incolith_parse::{parse_expr_with_options, parse_with_options, ParseError, ParseOptions};

    // ParseError is boxed so Result<T, ParseError> carries only pointer-sized Err payloads.
    assert_eq!(
        std::mem::size_of::<ParseError>(),
        std::mem::size_of::<usize>()
    );

    // 1. Lowering max_recursion_depth rejects nesting beyond the configured limit.
    let strict_opts = ParseOptions::new().with_max_recursion_depth(4);
    assert_eq!(strict_opts.max_recursion_depth, 4);

    let (ok_expr, ok_errs) = parse_expr_with_options("(((1)))", strict_opts);
    assert!(
        ok_errs.is_empty(),
        "4-deep expr should succeed: {:?}",
        ok_errs
    );
    assert!(matches!(ok_expr.kind, ExprKind::Parenthesized(_)));

    let (_, err_list) = parse_expr_with_options("((((1))))", strict_opts);
    assert_eq!(*err_list[0].kind(), ParseErrorKind::RecursionLimitExceeded);
    assert!(err_list[0].message().contains("(4)"));

    let prog_out = parse_with_options("{{{{{1}}}}}", strict_opts);
    assert!(prog_out.errors.iter().any(
        |e| *e.kind() == ParseErrorKind::RecursionLimitExceeded && e.message().contains("(4)")
    ));

    // 2. Raising max_recursion_depth on a thread with an explicit stack size (8 MiB) succeeds.
    let raised_opts = ParseOptions::new().with_max_recursion_depth(256);
    let deep_parens = format!("{}1{}", "(".repeat(255), ")".repeat(255));
    let (deep_expr, deep_errs) = std::thread::Builder::new()
        .stack_size(8 * 1024 * 1024)
        .spawn(move || parse_expr_with_options(&deep_parens, raised_opts))
        .expect("spawn parser thread")
        .join()
        .expect("join parser thread");
    assert!(
        deep_errs.is_empty(),
        "256-deep expr with raised limit and 8 MiB stack should succeed: {:?}",
        deep_errs
    );
    assert!(matches!(deep_expr.kind, ExprKind::Parenthesized(_)));
}

#[test]
fn test_avoid_exponential_backtracking_in_types() {
    // 1. Deeply nested parenthesized types must parse linearly (would take 2^64 without pre-scan/memo).
    let deep_paren_ty = format!("{}int{}", "(".repeat(64), ")".repeat(64));
    let mut ty_parser = Parser::new(&deep_paren_ty);
    let parsed_ty = ty_parser
        .parse_type()
        .expect("64-deep parenthesized type should parse without exponential blowup");
    assert!(ty_parser.errors().is_empty());
    assert!(matches!(parsed_ty.kind, TypeKind::Parenthesized(_)));

    // 2. Parenthesized function types and higher-order function types still parse accurately.
    let nested_fn = parse_type_ok("(((int) => void))");
    assert!(matches!(nested_fn.kind, TypeKind::Parenthesized(_)));

    let higher_order = parse_type_ok("(((int) => void) => bool)");
    let TypeKind::Parenthesized(inner_fn) = higher_order.kind else {
        panic!("expected outer Parenthesized type");
    };
    let TypeKind::Function(fn_ty) = inner_fn.kind else {
        panic!("expected Function type inside parens");
    };
    assert_eq!(fn_ty.params.len(), 1);
    assert!(matches!(fn_ty.params[0].ty.kind, TypeKind::Function(_)));

    // 3. Option A: missing `=>` in function-like type annotation falls back and errors cleanly.
    let mut missing_arrow = Parser::new("(a: int, b: string)");
    assert!(missing_arrow.parse_type().is_err());
}

#[test]
fn test_avoid_exponential_backtracking_in_sizeof_and_generics() {
    // 1. Nested `sizeof(A[sizeof(...) + 1] + 1)` must avoid 2^N reparsing.
    let mut nested_sizeof = "A[0] + 1".to_string();
    for _ in 0..48 {
        nested_sizeof = format!("sizeof(A[{}] + 1)", nested_sizeof);
    }
    let (sizeof_expr, sizeof_errs) = parse_expr(&nested_sizeof);
    assert!(
        sizeof_errs.is_empty(),
        "unexpected errors: {:?}",
        sizeof_errs
    );
    assert!(matches!(
        &sizeof_expr.kind,
        ExprKind::Sizeof(SizeofTarget::Expr(_))
    ));

    // Confirm valid sizeof(type) and sizeof(expr) distinctions remain intact.
    let sizeof_ty = parse_expr_ok("sizeof(int[4])");
    assert!(matches!(
        sizeof_ty.kind,
        ExprKind::Sizeof(SizeofTarget::Type(_))
    ));

    // 2. Long chained `<` comparisons must avoid O(N^2) rescanning.
    let chain = (0..1500)
        .map(|i| format!("x{i}"))
        .collect::<Vec<_>>()
        .join(" < ");
    let (chain_expr, chain_errs) = parse_expr(&chain);
    assert!(chain_errs.is_empty(), "unexpected errors: {:?}", chain_errs);
    assert!(matches!(
        chain_expr.kind,
        ExprKind::Binary {
            op: BinaryOp::Lt,
            ..
        }
    ));

    // 3. Mixed generic call inside a relational `<` chain still parses accurately.
    let mixed = parse_expr_ok("a < b<int>(1) < c");
    let ExprKind::Binary {
        op: BinaryOp::Lt,
        left,
        ..
    } = mixed.kind
    else {
        panic!("expected outer Lt");
    };
    let ExprKind::Binary {
        op: BinaryOp::Lt,
        right: mid,
        ..
    } = left.kind
    else {
        panic!("expected inner Lt");
    };
    assert!(matches!(mid.kind, ExprKind::Call { .. }));

    // 4. `new` followed by chained `<` comparisons avoids quadratic backtracking.
    let new_chain = format!(
        "new {}",
        (0..80)
            .map(|i| format!("x{i}"))
            .collect::<Vec<_>>()
            .join(" < ")
    );
    let (new_expr, new_errs) = parse_expr(&new_chain);
    assert!(new_errs.is_empty(), "unexpected errors: {:?}", new_errs);
    assert!(matches!(
        new_expr.kind,
        ExprKind::Binary {
            op: BinaryOp::Lt,
            ..
        }
    ));
}

#[test]
fn test_parenthesized_expressions_disambiguated_from_arrow_params() {
    // 1. Arrow functions returning parenthesized object literals.
    let obj_arrow_1 = parse_expr_ok("() => ({ x: y })");
    let ExprKind::ArrowFunction(af1) = obj_arrow_1.kind else {
        panic!("expected ArrowFunction");
    };
    let ArrowBody::Expr(body1) = af1.body else {
        panic!("expected Expr body");
    };
    assert!(matches!(
        body1.kind,
        ExprKind::Parenthesized(ref inner) if matches!(inner.kind, ExprKind::Object(_))
    ));

    let obj_arrow_2 = parse_expr_ok("() => ({ x, y })");
    let ExprKind::ArrowFunction(af2) = obj_arrow_2.kind else {
        panic!("expected ArrowFunction");
    };
    let ArrowBody::Expr(body2) = af2.body else {
        panic!("expected Expr body");
    };
    assert!(matches!(
        body2.kind,
        ExprKind::Parenthesized(ref inner) if matches!(inner.kind, ExprKind::Object(_))
    ));

    // 2. Parenthesized array literals (with member access and spread elements).
    let arr_member = parse_expr_ok("([1, 2, 3]).length");
    assert!(matches!(
        arr_member.kind,
        ExprKind::Member {
            ref target,
            is_optional: false,
            ..
        } if matches!(
            target.kind,
            ExprKind::Parenthesized(ref inner) if matches!(inner.kind, ExprKind::Array(_))
        )
    ));

    let arr_spread = parse_expr_ok("([a, ...rest])");
    assert!(matches!(
        arr_spread.kind,
        ExprKind::Parenthesized(ref inner) if matches!(inner.kind, ExprKind::Array(_))
    ));

    // 3. Parenthesized assignments, `while` condition idiom, and sequence expressions.
    let paren_assign = parse_expr_ok("(a = 1)");
    assert!(matches!(
        paren_assign.kind,
        ExprKind::Parenthesized(ref inner) if matches!(inner.kind, ExprKind::Assign { .. })
    ));

    let while_assign = parse_stmt_ok("while ((c = next()) != null) {}");
    assert!(matches!(while_assign.kind, StmtKind::While(_)));

    let seq_assign = parse_expr_ok("(a, b = 1)");
    assert!(matches!(
        seq_assign.kind,
        ExprKind::Sequence(ref items)
            if items.len() == 2 && matches!(items[1].kind, ExprKind::Assign { .. })
    ));

    let seq_arr = parse_expr_ok("(a, [1, 2])");
    assert!(matches!(
        seq_arr.kind,
        ExprKind::Sequence(ref items)
            if items.len() == 2 && matches!(items[1].kind, ExprKind::Array(_))
    ));

    // 4. Ternary `:` immediately following parenthesized object/assignment expressions.
    let ternary_obj = parse_expr_ok("cond ? ({ x: y }) : ({ a: b })");
    assert!(matches!(
        ternary_obj.kind,
        ExprKind::Ternary {
            ref then_expr,
            ref else_expr,
            ..
        } if matches!(then_expr.kind, ExprKind::Parenthesized(_))
            && matches!(else_expr.kind, ExprKind::Parenthesized(_))
    ));

    let ternary_assign = parse_expr_ok("cond ? (a = 1) : b");
    assert!(matches!(
        ternary_assign.kind,
        ExprKind::Ternary {
            ref then_expr,
            ..
        } if matches!(then_expr.kind, ExprKind::Parenthesized(_))
    ));

    // 5. Destructuring & default-value arrow functions still parse as ArrowFunction when `=>` follows.
    let destruct_arrow = parse_expr_ok("([a, b], { x, y = 1 }): int => x + y + a");
    let ExprKind::ArrowFunction(af_destruct) = destruct_arrow.kind else {
        panic!("expected destructuring ArrowFunction");
    };
    assert_eq!(af_destruct.params.params.len(), 2);
    assert!(af_destruct.return_type.is_some());

    // 6. Deeply nested `(a = (b = ... = 1))` avoids O(2^N) fallback blowup.
    // Note: each `(v = ...)` nesting consumes 2 recursion levels (grouping + assign rhs),
    // so 48 levels reach depth ~97 (< MAX_RECURSION_DEPTH = 128) while still exceeding 2^48 if exponential.
    let mut deep_assign = "v48 = 1".to_string();
    for i in (0..48).rev() {
        deep_assign = format!("v{i} = ({deep_assign})");
    }
    let deep_nested = format!("({deep_assign})");
    let (deep_expr, deep_errs) = parse_expr(&deep_nested);
    assert!(deep_errs.is_empty(), "unexpected errors: {:?}", deep_errs);
    assert!(matches!(deep_expr.kind, ExprKind::Parenthesized(_)));

    // Also nested ternary + assignment chain to exercise `failed_arrow_expr_parens`.
    let mut deep_ternary_inner = "x = 1".to_string();
    for i in 0..40 {
        deep_ternary_inner = format!("(t{i} = {deep_ternary_inner})");
    }
    let deep_ternary = format!("cond ? {deep_ternary_inner} : fallback");
    let (dt_expr, dt_errs) = parse_expr(&deep_ternary);
    assert!(dt_errs.is_empty(), "unexpected errors: {:?}", dt_errs);
    assert!(matches!(dt_expr.kind, ExprKind::Ternary { .. }));
}

#[test]
fn test_is_and_as_with_ternary_and_optional_types() {
    // 1. Basic `is` and `as` before ternary `? :` must not steal `?` as `T?`.
    let is_tern = parse_expr_ok(r#"x is int ? "int" : "other""#);
    let ExprKind::Ternary { condition, .. } = is_tern.kind else {
        panic!("expected Ternary");
    };
    assert!(matches!(
        condition.kind,
        ExprKind::TypeTest { ref ty, .. } if ty.kind == TypeKind::Predefined(PredefinedType::Int)
    ));

    let entity_tern = parse_expr_ok(r#"entity is Player ? entity.name : "NPC""#);
    assert!(matches!(
        entity_tern.kind,
        ExprKind::Ternary { ref condition, .. } if matches!(condition.kind, ExprKind::TypeTest { .. })
    ));

    let as_tern = parse_expr_ok("v as bool ? 1 : 0");
    let ExprKind::Ternary {
        condition: as_cond, ..
    } = as_tern.kind
    else {
        panic!("expected Ternary for `as`");
    };
    assert!(matches!(
        as_cond.kind,
        ExprKind::Cast { ref ty, .. } if ty.kind == TypeKind::Predefined(PredefinedType::Bool)
    ));

    // 2. Consecutive `? ?`: first is Optional (`int?`), second is ternary `?`.
    let double_q = parse_expr_ok("x is int? ? 1 : 2");
    let ExprKind::Ternary {
        condition: dq_cond, ..
    } = double_q.kind
    else {
        panic!("expected Ternary after `int?`");
    };
    assert!(matches!(
        dq_cond.kind,
        ExprKind::TypeTest { ref ty, .. } if matches!(ty.kind, TypeKind::Optional(_))
    ));

    // 3. Trailing `?` after prefix pointer types and function return types.
    let ptr_tern = parse_expr_ok("x is *int ? 1 : 0");
    assert!(matches!(
        ptr_tern.kind,
        ExprKind::Ternary { ref condition, .. }
            if matches!(condition.kind, ExprKind::TypeTest { ref ty, .. } if matches!(ty.kind, TypeKind::Pointer { .. }))
    ));

    let fn_tern = parse_expr_ok("x is () => int ? 1 : 0");
    assert!(matches!(
        fn_tern.kind,
        ExprKind::Ternary { ref condition, .. }
            if matches!(condition.kind, ExprKind::TypeTest { ref ty, .. } if matches!(ty.kind, TypeKind::Function(_)))
    ));

    // 4. Delimited inner `?` stays Optional while outer `?` starts ternary.
    let generic_opt = parse_expr_ok("x is Box<int?> ? 1 : 0");
    let ExprKind::Ternary {
        condition: gen_cond,
        ..
    } = generic_opt.kind
    else {
        panic!("expected Ternary after Box<int?>");
    };
    let ExprKind::TypeTest { ty: box_ty, .. } = gen_cond.kind else {
        panic!("expected TypeTest");
    };
    let TypeKind::Reference(box_ref) = box_ty.kind else {
        panic!("expected TypeReference");
    };
    assert!(matches!(
        box_ref.type_arguments.as_ref().unwrap().args[0].kind,
        TypeKind::Optional(_)
    ));

    let paren_opt = parse_expr_ok("x is (int?) ? 1 : 0");
    assert!(matches!(
        paren_opt.kind,
        ExprKind::Ternary { ref condition, .. }
            if matches!(condition.kind, ExprKind::TypeTest { ref ty, .. } if matches!(ty.kind, TypeKind::Parenthesized(_)))
    ));

    // 5. Disambiguation of `?` followed by `[` (`int?[]` vs `? [1, 2] : [3, 4]`).
    let opt_arr_cast = parse_expr_ok("x as int?[]");
    let ExprKind::Cast { ty: arr_ty, .. } = opt_arr_cast.kind else {
        panic!("expected Cast");
    };
    assert!(matches!(
        arr_ty.kind,
        TypeKind::DynamicArray(ref inner) if matches!(inner.kind, TypeKind::Optional(_))
    ));

    let opt_arr_before_tern = parse_expr_ok("x as int?[] ? [1] : [2]");
    assert!(matches!(
        opt_arr_before_tern.kind,
        ExprKind::Ternary { ref condition, .. }
            if matches!(condition.kind, ExprKind::Cast { ref ty, .. } if matches!(ty.kind, TypeKind::DynamicArray(_)))
    ));

    let arr_branch_tern = parse_expr_ok("x is int ? [1, 2] : [3, 4]");
    let ExprKind::Ternary {
        condition: arr_cond,
        then_expr,
        else_expr,
        ..
    } = arr_branch_tern.kind
    else {
        panic!("expected Ternary with array branches");
    };
    assert!(matches!(arr_cond.kind, ExprKind::TypeTest { .. }));
    assert!(matches!(then_expr.kind, ExprKind::Array(_)));
    assert!(matches!(else_expr.kind, ExprKind::Array(_)));

    // 6. Optional types preserved in non-ternary / outer-ternary / switch-guard contexts.
    let eq_opt = parse_expr_ok("x is int? == true");
    assert!(matches!(
        eq_opt.kind,
        ExprKind::Binary {
            op: BinaryOp::Eq,
            ref left,
            ..
        } if matches!(left.kind, ExprKind::TypeTest { ref ty, .. } if matches!(ty.kind, TypeKind::Optional(_)))
    ));

    let call_opt = parse_expr_ok("f(x is int?)");
    assert!(matches!(call_opt.kind, ExprKind::Call { .. }));

    let add_opt_in_outer = parse_expr_ok("flag ? x as int? + 1 : 0");
    let ExprKind::Ternary {
        then_expr: outer_then,
        ..
    } = add_opt_in_outer.kind
    else {
        panic!("expected outer Ternary");
    };
    assert!(matches!(
        outer_then.kind,
        ExprKind::Binary {
            op: BinaryOp::Add,
            ref left,
            ..
        } if matches!(left.kind, ExprKind::Cast { ref ty, .. } if matches!(ty.kind, TypeKind::Optional(_)))
    ));

    let nested_tern = parse_expr_ok("flag ? x is int ? 1 : 2 : 0");
    let ExprKind::Ternary {
        then_expr: inner_t, ..
    } = nested_tern.kind
    else {
        panic!("expected outer Ternary");
    };
    assert!(matches!(inner_t.kind, ExprKind::Ternary { .. }));

    let sw_guard = parse_stmt_ok("switch (v) { case n when n is int? + 1 : break; }");
    assert!(matches!(sw_guard.kind, StmtKind::Switch { .. }));

    // 7. Linear time on long chain of `x is int?` without colons.
    let long_chain = (0..500)
        .map(|_| "x is int?")
        .collect::<Vec<_>>()
        .join(" && ");
    let (long_expr, long_errs) = parse_expr(&long_chain);
    assert!(long_errs.is_empty(), "unexpected errors: {:?}", long_errs);
    assert!(matches!(
        long_expr.kind,
        ExprKind::Binary {
            op: BinaryOp::LogicalAnd,
            ..
        }
    ));
}

#[test]
fn test_utf8_slice_safety_and_unicode_escape_validation() {
    use incolith_lexer::Token;
    use incolith_parse::TokenStream;

    // 1. `\uXXXX` with multibyte UTF-8 characters must return InvalidLiteral without panicking.
    let mb_u4_src = r#""\uあい""#;
    let mb_u4_tok = Token::new(
        TokenKind::StringLiteral,
        Span::new(0, mb_u4_src.len()),
        false,
    );
    let mut p_u4 = Parser::from_stream(TokenStream::from_tokens(mb_u4_src, vec![mb_u4_tok]));
    let err_u4 = p_u4.parse_literal_token(mb_u4_tok).unwrap_err();
    assert!(matches!(err_u4.kind(), ParseErrorKind::InvalidLiteral(_)));

    // `\u+123` (non-hexdigit '+' in 4-digit form) must also be rejected.
    let plus_u4_src = r#""\u+123""#;
    let plus_u4_tok = Token::new(
        TokenKind::StringLiteral,
        Span::new(0, plus_u4_src.len()),
        false,
    );
    let mut p_plus4 = Parser::from_stream(TokenStream::from_tokens(plus_u4_src, vec![plus_u4_tok]));
    assert!(matches!(
        p_plus4.parse_literal_token(plus_u4_tok).unwrap_err().kind(),
        ParseErrorKind::InvalidLiteral(_)
    ));

    // 2. `\u{...}` validation matches lexer rules (1..=6 ASCII hex digits, no '+' or >6 digits).
    for bad_brace in [r#""\u{+41}""#, r#""\u{0000041}""#, r#""\u{}""#] {
        let tok = Token::new(
            TokenKind::StringLiteral,
            Span::new(0, bad_brace.len()),
            false,
        );
        let mut p = Parser::from_stream(TokenStream::from_tokens(bad_brace, vec![tok]));
        let err = p.parse_literal_token(tok).unwrap_err();
        assert!(
            matches!(err.kind(), ParseErrorKind::InvalidLiteral(_)),
            "expected InvalidLiteral for {bad_brace}"
        );
    }

    // 3. `TokenStream::slice` and `strip_delimiters` must not panic on non-char-boundary Spans.
    let utf8_src = "あいう";
    let bad_stream = TokenStream::from_tokens(utf8_src, Vec::new());
    assert_eq!(bad_stream.slice(Span::new(1, 5)), "");

    let bad_char_src = r#""あ""#;
    let bad_split_tok = Token::new(TokenKind::StringLiteral, Span::new(0, 3), false);
    let mut p_strip =
        Parser::from_stream(TokenStream::from_tokens(bad_char_src, vec![bad_split_tok]));
    let err_strip = p_strip.parse_literal_token(bad_split_tok).unwrap_err();
    assert!(matches!(
        err_strip.kind(),
        ParseErrorKind::InvalidLiteral(_)
    ));

    // 4. `CStringLiteral` defense-in-depth rejects interior NUL bytes from direct token inputs.
    let cstr_nul_src = r#"c"hi\0there""#;
    let cstr_tok = Token::new(
        TokenKind::CStringLiteral,
        Span::new(0, cstr_nul_src.len()),
        false,
    );
    let mut p_cstr = Parser::from_stream(TokenStream::from_tokens(cstr_nul_src, vec![cstr_tok]));
    let err_cstr = p_cstr.parse_literal_token(cstr_tok).unwrap_err();
    assert!(matches!(err_cstr.kind(), ParseErrorKind::InvalidLiteral(_)));
}

#[test]
fn test_braceless_if_do_return_and_eos_flag_isolation() {
    // 1. Bare `return` in single-statement `if ... else` / `do ... while` on the same line.
    let if_ret = parse_stmt_ok("if (cond) return else return 1");
    let StmtKind::If(if_node) = if_ret.kind else {
        panic!("expected If");
    };
    assert!(matches!(
        if_node.then_branch.kind,
        StmtKind::Return(ref r) if r.value.is_none()
    ));
    let else_branch = if_node.else_branch.expect("expected else branch");
    assert!(matches!(
        else_branch.kind,
        StmtKind::Return(ref r) if r.value.is_some()
    ));

    let do_ret = parse_stmt_ok("do return while (cond)");
    let StmtKind::DoWhile(do_node) = do_ret.kind else {
        panic!("expected DoWhile");
    };
    assert!(matches!(
        do_node.body.kind,
        StmtKind::Return(ref r) if r.value.is_none()
    ));

    let if_do_ret = parse_stmt_ok("if (cond) do return while (c) else work()");
    assert!(matches!(if_do_ret.kind, StmtKind::If(_)));

    // 2. `eos_allows_else` / `eos_allows_while` must not leak into `switch`, blocks, or struct types.
    let mut leaked_switch_else = Parser::new("if (a) switch (x) { case 1: y = 1 else work() }");
    let _ = leaked_switch_else.parse_stmt();
    assert!(
        leaked_switch_else.errors().iter().any(|e| matches!(
            e.kind(),
            ParseErrorKind::ExpectedEos {
                found: TokenKind::Else
            }
        )),
        "expected ExpectedEos(Else) inside switch arm, got: {:?}",
        leaked_switch_else.errors()
    );

    let mut leaked_switch_while =
        Parser::new("do switch (x) { case 1: y = 1 while (c) } while (d)");
    let _ = leaked_switch_while.parse_stmt();
    assert!(
        leaked_switch_while.errors().iter().any(|e| matches!(
            e.kind(),
            ParseErrorKind::ExpectedEos {
                found: TokenKind::While
            }
        )),
        "expected ExpectedEos(While) inside switch arm, got: {:?}",
        leaked_switch_while.errors()
    );

    let mut leaked_anon_struct = Parser::new("if (a) let x: { a: int else: int }");
    let _ = leaked_anon_struct.parse_stmt();
    assert!(
        leaked_anon_struct.errors().iter().any(|e| matches!(
            e.kind(),
            ParseErrorKind::ExpectedEos {
                found: TokenKind::Else
            }
        )),
        "expected ExpectedEos(Else) inside anonymous struct type, got: {:?}",
        leaked_anon_struct.errors()
    );

    let mut bad_do_else = Parser::new("if (a) do return else while (c)");
    assert!(bad_do_else.parse_stmt().is_err());
}

#[test]
fn test_contextual_get_set_respects_newlines() {
    let out = parse_program_ok(
        r#"
class AccessorDemo {
    get
    value: int
    public set
    #other: string
    static get /* multi-line
                  comment */
    flag: bool
    get prop(): int { return 1 }
    set #other(v: string) {}
    get(): int { return 2 }
}
"#,
    );

    assert_eq!(out.program.elements.len(), 1);
    let SourceElement::Decl(cls_decl) = &out.program.elements[0] else {
        panic!("expected Decl");
    };
    let DeclKind::Class(cls) = &cls_decl.kind else {
        panic!("expected Class");
    };
    assert_eq!(cls.members.len(), 9);

    assert!(matches!(
        &cls.members[0],
        ClassMember::Field(f) if matches!(&f.name, ClassElementName::Ident(id) if id.as_str() == "get")
            && f.ty.is_none()
            && f.init.is_none()
    ));
    assert!(matches!(
        &cls.members[1],
        ClassMember::Field(f) if matches!(&f.name, ClassElementName::Ident(id) if id.as_str() == "value")
    ));
    assert!(matches!(
        &cls.members[2],
        ClassMember::Field(f) if matches!(&f.name, ClassElementName::Ident(id) if id.as_str() == "set")
    ));
    assert!(matches!(
        &cls.members[3],
        ClassMember::Field(f) if matches!(&f.name, ClassElementName::Private(p) if p.as_str() == "#other")
    ));
    assert!(matches!(
        &cls.members[4],
        ClassMember::Field(f) if f.is_static
            && matches!(&f.name, ClassElementName::Ident(id) if id.as_str() == "get")
    ));
    assert!(matches!(
        &cls.members[5],
        ClassMember::Field(f) if matches!(&f.name, ClassElementName::Ident(id) if id.as_str() == "flag")
    ));
    assert!(matches!(
        &cls.members[6],
        ClassMember::GetterSetter(gs) if gs.kind == AccessorKind::Get
            && matches!(&gs.name, ClassElementName::Ident(id) if id.as_str() == "prop")
    ));
    assert!(matches!(
        &cls.members[7],
        ClassMember::GetterSetter(gs) if gs.kind == AccessorKind::Set
            && matches!(&gs.name, ClassElementName::Private(p) if p.as_str() == "#other")
    ));
    assert!(matches!(
        &cls.members[8],
        ClassMember::Method(m) if matches!(&m.name, ClassElementName::Ident(id) if id.as_str() == "get")
    ));
}

#[test]
fn test_optional_chain_rejected_as_assignment_and_update_target() {
    // 1. Direct and nested optional chains must be rejected for `=`, `+=`, `++`, and `--`.
    for invalid_src in [
        "obj?.prop = 1",
        "obj?.prop += 1",
        "arr?.[0] = 1",
        "obj?.a.b = 1",
        "arr?.[0].prop = 1",
        "(obj?.a)[0] = 1",
        "obj?.get().x = 1",
        "obj?.prop++",
        "++obj?.prop",
        "arr?.[0]--",
        "--arr?.[0]",
        "1++",
        "++1",
        "(a + b)++",
    ] {
        let mut parser = Parser::new(invalid_src);
        let _ = parser
            .parse_expr()
            .expect("invalid target recovers with diagnostic");
        assert!(
            parser
                .errors()
                .iter()
                .any(|e| *e.kind() == ParseErrorKind::InvalidAssignmentTarget),
            "expected InvalidAssignmentTarget for `{invalid_src}`, got: {:?}",
            parser.errors()
        );
    }

    // 2. Non-optional targets, `!`-unwrapped optional results, and optional call arguments stay valid.
    for valid_src in [
        "obj.prop = 1",
        "arr[0] += 1",
        "(obj?.a)!.b = 1",
        "foo(obj?.a).b = 1",
        "++obj.prop",
        "arr[0]--",
        "(*p)++",
        "++(*p)",
    ] {
        let _ = parse_expr_ok(valid_src);
    }
}

#[test]
fn test_lexer_error_span_newline_preservation_and_total_cap() {
    use incolith_parse::stream::MAX_TOTAL_LEXER_ERRORS;

    // 1. Invalid token after comments/newlines reports exact Span (with base_offset) and
    //    preserves `has_leading_newline` on the following statement so no ExpectedEos cascades.
    let src = "let a = 1\n// skip this comment\n  @ let b = 2";
    let at_offset = src.find('@').expect("'@' present");
    let (stream, errs) = incolith_parse::TokenStream::with_offset(src, 100);
    assert_eq!(errs.len(), 1);
    assert!(matches!(errs[0].kind(), ParseErrorKind::LexerError(_)));
    assert_eq!(
        errs[0].span(),
        Span::new(100 + at_offset, 100 + at_offset + 1)
    );
    let mut parser_from_stream = Parser::from_stream(stream);
    let _ = parser_from_stream.parse_program();
    assert!(
        parser_from_stream.errors().is_empty(),
        "no cascading ExpectedEos expected after newline-preserved lexer error: {:?}",
        parser_from_stream.errors()
    );

    // Also verify end-to-end `parse()` has only the single LexerError.
    let out = parse("let a = 1\n@ let b = 2");
    assert_eq!(out.errors.len(), 1);
    assert!(matches!(
        out.errors[0].kind(),
        ParseErrorKind::LexerError(_)
    ));
    assert_eq!(out.program.elements.len(), 2);

    // 2. Alternating invalid/valid tokens (`@a@a...`) terminate at MAX_TOTAL_LEXER_ERRORS.
    let alternating = "@a".repeat(MAX_TOTAL_LEXER_ERRORS + 500);
    let (capped_stream, capped_errs) = incolith_parse::TokenStream::new(&alternating);
    assert_eq!(capped_errs.len(), MAX_TOTAL_LEXER_ERRORS);
    // Stream must still terminate cleanly at EOF.
    let mut p_capped = Parser::from_stream(capped_stream);
    while !p_capped.is_eof() {
        p_capped.bump();
    }
}

#[test]
fn test_switch_error_recovery_preserves_arms_and_statements() {
    // 1. Partial statement consumption failing on next-line `let` inside a switch arm
    //    must not eat the following valid `let ok = 1` statement.
    let arm_recovery_src = r#"
switch (x) {
    case 1:
        let broken =
        let ok = 1
    case 2:
        return 2
}
"#;
    let mut p1 = Parser::new(arm_recovery_src);
    let sw1 = p1.parse_stmt().expect("switch should recover");
    assert_eq!(p1.errors().len(), 1, "errors: {:?}", p1.errors());
    let StmtKind::Switch(s1) = sw1.kind else {
        panic!("expected Switch");
    };
    assert_eq!(s1.cases.len(), 2);
    let SwitchCase::Case { body: body1, .. } = &s1.cases[0] else {
        panic!("expected Case 1");
    };
    assert_eq!(body1.len(), 2);
    assert_eq!(body1[0].kind, StmtKind::Error);
    assert!(matches!(body1[1].kind, StmtKind::Variable(_)));

    // 0-token consumption failure inside an arm also recovers cleanly without infinite loops.
    let zero_progress_src = "switch (x) {\n case 1:\n )\n let ok = 1\n}";
    let mut p_zero = Parser::new(zero_progress_src);
    let sw_zero = p_zero.parse_stmt().expect("switch should recover");
    assert_eq!(p_zero.errors().len(), 1);
    let StmtKind::Switch(sz) = sw_zero.kind else {
        panic!("expected Switch");
    };
    let SwitchCase::Case { body: bz, .. } = &sz.cases[0] else {
        panic!("expected Case");
    };
    assert_eq!(bz.len(), 2);
    assert_eq!(bz[0].kind, StmtKind::Error);
    assert!(matches!(bz[1].kind, StmtKind::Variable(_)));

    // 2. Stray statements outside `case`/`default` must produce a single error without
    //    cascading at every `let`/`return` keyword.
    let stray_src = r#"
switch (x) {
    let a = 1;
    let b = 2
    return a
    foo { let inner = 1 }
    case 1:
        work()
}
"#;
    let mut p2 = Parser::new(stray_src);
    let sw2 = p2.parse_stmt().expect("switch should recover");
    assert_eq!(
        p2.errors().len(),
        1,
        "stray pre-case statements must not cascade: {:?}",
        p2.errors()
    );
    let StmtKind::Switch(s2) = sw2.kind else {
        panic!("expected Switch");
    };
    assert_eq!(s2.cases.len(), 1);

    // Missing `:` after `case 1` recovers directly to `case 2:` without cascading on inner stmts.
    let missing_colon_src = r#"
switch (x) {
    case 1
        let a = 1
        return a
    case 2:
        work()
}
"#;
    let mut p3 = Parser::new(missing_colon_src);
    let sw3 = p3.parse_stmt().expect("switch should recover");
    assert_eq!(
        p3.errors().len(),
        1,
        "missing colon should not cascade across statements: {:?}",
        p3.errors()
    );
    let StmtKind::Switch(s3) = sw3.kind else {
        panic!("expected Switch");
    };
    assert_eq!(s3.cases.len(), 1);
}

#[test]
fn test_single_pass_template_string_parsing() {
    // 1. Multi-line interpolation expressions succeed inside `${ ... }` grouping scope.
    let multiline = parse_expr_ok("`sum = ${a +\n b}`");
    let ExprKind::TemplateString(parts) = &multiline.kind else {
        panic!("expected TemplateString");
    };
    assert_eq!(parts.len(), 2);
    assert_eq!(parts[0], TemplateStringPart::String("sum = ".to_string()));
    assert!(matches!(parts[1], TemplateStringPart::Expr(_)));

    // 2. Nested templates parse cleanly with accurate AST structure and spans.
    let nested = parse_expr_ok("`outer ${`mid ${1 + 2}`} end`");
    let ExprKind::TemplateString(outer_parts) = &nested.kind else {
        panic!("expected outer TemplateString");
    };
    assert_eq!(outer_parts.len(), 3);
    assert_eq!(
        outer_parts[0],
        TemplateStringPart::String("outer ".to_string())
    );
    assert_eq!(
        outer_parts[2],
        TemplateStringPart::String(" end".to_string())
    );
    let TemplateStringPart::Expr(inner_expr) = &outer_parts[1] else {
        panic!("expected nested template expr");
    };
    let ExprKind::TemplateString(inner_parts) = &inner_expr.kind else {
        panic!("expected inner TemplateString");
    };
    assert_eq!(inner_parts.len(), 2);
    assert_eq!(
        inner_parts[0],
        TemplateStringPart::String("mid ".to_string())
    );

    // 3. Empty interpolation reports syntax error and recovers the rest of the template.
    let (empty_expr, empty_errs) = parse_expr("`hi ${} there`");
    assert_eq!(empty_errs.len(), 1);
    assert!(empty_errs[0].message().contains("cannot be empty"));
    let ExprKind::TemplateString(empty_parts) = empty_expr.kind else {
        panic!("expected TemplateString");
    };
    assert_eq!(empty_parts.len(), 3);
    assert_eq!(
        empty_parts[2],
        TemplateStringPart::String(" there".to_string())
    );

    // 4. Trailing tokens inside `${ ... }` recover cleanly at `}` including past nested templates.
    let (trailing_expr, trailing_errs) = parse_expr("`a ${1 `b ${2}` } c`");
    assert!(!trailing_errs.is_empty());
    let ExprKind::TemplateString(trailing_parts) = trailing_expr.kind else {
        panic!("expected TemplateString");
    };
    assert_eq!(
        trailing_parts.last(),
        Some(&TemplateStringPart::String(" c".to_string()))
    );

    // 5. Pure template nesting respects `max_recursion_depth` without allocating sub-parsers.
    use incolith_parse::{parse_expr_with_options, ParseOptions};
    let strict_opts = ParseOptions::new().with_max_recursion_depth(3);
    let deep_tpl = format!("{}`1`{}", "`${".repeat(4), "}`".repeat(4));
    let (_, deep_errs) = parse_expr_with_options(&deep_tpl, strict_opts);
    assert!(deep_errs
        .iter()
        .any(|e| *e.kind() == ParseErrorKind::RecursionLimitExceeded));

    // 6. Unclosed interpolation does not hang or panic.
    let unclosed_out = parse("let s = `hi ${x");
    assert!(unclosed_out.has_errors());
}

#[test]
fn test_generic_grouping_newline_boundary_and_param_consistency() {
    // 1. `<...>` type arguments and type parameters allow multiline postfix type syntax.
    let ty_args = parse_type_ok("Box<int\n[]\n?>");
    let TypeKind::Reference(outer_ref) = ty_args.kind else {
        panic!("expected TypeKind::Reference");
    };
    let args = outer_ref.type_arguments.expect("expected type arguments");
    assert_eq!(args.args.len(), 1);
    assert!(matches!(args.args[0].kind, TypeKind::Optional(_)));

    let generic_fn = parse("function f<T extends int\n[] = int\n[]>(x: T) {}");
    assert!(
        !generic_fn.has_errors(),
        "multiline type parameters should parse without error: {:?}",
        generic_fn.errors
    );
    assert_eq!(generic_fn.program.elements.len(), 1);

    // 2. Extern parameter lists continue across newlines just like normal parameter lists.
    let extern_prog = parse("extern \"C\" function printf(\n fmt: *char,\n ...\n): int;");
    assert!(
        !extern_prog.has_errors(),
        "multiline extern parameter list should parse without error: {:?}",
        extern_prog.errors
    );
    assert_eq!(extern_prog.program.elements.len(), 1);

    // 3. `parse_primary_type` stops before `<` on a new line outside `(...)` / `<...>`,
    //    so a subsequent generic arrow expression on the next line is parsed separately.
    let block = parse_block_ok("{\n let x: Foo\n<T>(a: T) => a\n}");
    assert_eq!(block.statements.len(), 2);
    let StmtKind::Variable(var_stmt) = &block.statements[0].kind else {
        panic!("expected Variable statement");
    };
    let ty = var_stmt.declarations[0]
        .ty
        .as_ref()
        .expect("expected annotation");
    let TypeKind::Reference(type_ref) = &ty.kind else {
        panic!("expected TypeKind::Reference");
    };
    assert!(
        type_ref.type_arguments.is_none(),
        "newline `<T>` must not attach to `Foo`"
    );
    let StmtKind::Expr(arrow_expr) = &block.statements[1].kind else {
        panic!("expected Expr statement");
    };
    assert!(matches!(arrow_expr.kind, ExprKind::ArrowFunction(_)));

    // 4. Inside `(...)`, generic struct instantiation `Pair<T>\n{ ... }` works across newlines,
    //    matching non-generic `Point\n{ ... }`.
    let non_generic = parse_expr_ok("(Point\n{ a: 1 })");
    let ExprKind::Parenthesized(inner_ng) = non_generic.kind else {
        panic!("expected Parenthesized");
    };
    assert!(matches!(inner_ng.kind, ExprKind::StructInstantiation(_)));

    let generic = parse_expr_ok("(Pair<int>\n{ a: 1 })");
    let ExprKind::Parenthesized(inner_g) = generic.kind else {
        panic!("expected Parenthesized");
    };
    let ExprKind::StructInstantiation(si) = inner_g.kind else {
        panic!("expected generic StructInstantiation across newline inside grouping");
    };
    assert!(si.type_arguments.is_some());
}

#[test]
fn test_braced_literals_patterns_attributes_grouping_and_block_reset() {
    // 1. Multiline expressions inside object literals and struct instantiations continue seamlessly.
    let obj =
        parse_expr_ok("{\n timeout: base\n + extra,\n run() {\n let v = foo\n (bar).baz()\n }\n}");
    let ExprKind::Object(members) = obj.kind else {
        panic!("expected Object literal");
    };
    assert_eq!(members.len(), 2);
    assert!(matches!(
        &members[0],
        ObjectMember::Property {
            value: Expr {
                kind: ExprKind::Binary {
                    op: BinaryOp::Add,
                    ..
                },
                ..
            },
            ..
        }
    ));

    // Inside the object method's statement block, `grouping_depth` is reset to 0 so
    // `let v = foo` and `(bar).baz()` remain two separate statements rather than `foo(bar)`.
    let ObjectMember::Method(method) = &members[1] else {
        panic!("expected ObjectMethod");
    };
    assert_eq!(
        method.body.statements.len(),
        2,
        "block statements inside object literal method must keep newline boundaries"
    );
    assert!(matches!(
        method.body.statements[0].kind,
        StmtKind::Variable(_)
    ));
    assert!(matches!(method.body.statements[1].kind, StmtKind::Expr(_)));

    // 2. Multiline expressions inside struct instantiation bodies.
    let point = parse_expr_ok("Point {\n x: startX\n + offsetX,\n y: 0\n}");
    let ExprKind::StructInstantiation(si) = point.kind else {
        panic!("expected StructInstantiation");
    };
    assert_eq!(si.fields.len(), 2);
    assert!(matches!(
        &si.fields[0],
        StructFieldInit::Field {
            value: Some(Expr {
                kind: ExprKind::Binary {
                    op: BinaryOp::Add,
                    ..
                },
                ..
            }),
            ..
        }
    ));

    // 3. Multiline default expression in object destructuring pattern.
    let pat_stmt = parse_stmt_ok("const {\n port = defaultPort\n + 1\n} = env");
    let StmtKind::Variable(vstmt) = pat_stmt.kind else {
        panic!("expected Variable stmt");
    };
    let BindingTarget::Object { props, .. } = &vstmt.declarations[0].target else {
        panic!("expected Object binding target");
    };
    assert!(matches!(
        &props[0],
        ObjectPatternProp::Property {
            default: Some(expr),
            ..
        } if matches!(expr.kind, ExprKind::Binary { op: BinaryOp::Add, .. })
    ));

    // 4. Multiline attribute value `#[doc = "a"\n + "b"]`.
    let attr_prog = parse("#[doc = \"hello \"\n + \"world\"]\nfunction greet() {}");
    assert!(
        !attr_prog.has_errors(),
        "multiline attribute value should parse cleanly: {:?}",
        attr_prog.errors
    );
    assert_eq!(attr_prog.program.elements.len(), 1);

    // 5. Arrow block inside call grouping also isolates block statements from outer grouping_depth.
    let call_with_arrow = parse_expr_ok("items.map(item => {\n let a = foo\n +bar\n})");
    let ExprKind::Call { args, .. } = call_with_arrow.kind else {
        panic!("expected Call");
    };
    let ExprKind::ArrowFunction(arrow) = &args[0].expr.kind else {
        panic!("expected ArrowFunction arg");
    };
    let ArrowBody::Block(arrow_block) = &arrow.body else {
        panic!("expected ArrowBody::Block");
    };
    assert_eq!(arrow_block.statements.len(), 2);
    assert!(matches!(
        arrow_block.statements[0].kind,
        StmtKind::Variable(_)
    ));
    assert!(matches!(arrow_block.statements[1].kind, StmtKind::Expr(_)));
}

#[test]
fn test_parser_3_2_ternary_float_node_id_and_diagnostics() {
    // 1. Ternary branches containing `()` or `(a)` before `: b => b` must not steal the `:`.
    let ternary_unit = parse_expr_ok("cond ? () : b => b");
    let ExprKind::Ternary {
        then_expr: then_u,
        else_expr: else_u,
        ..
    } = ternary_unit.kind
    else {
        panic!("expected Ternary for `cond ? () : b => b`");
    };
    assert!(matches!(then_u.kind, ExprKind::Literal(_)));
    assert!(matches!(else_u.kind, ExprKind::ArrowFunction(_)));

    let ternary_paren = parse_expr_ok("cond ? (a) : b => b");
    let ExprKind::Ternary {
        then_expr: then_p,
        else_expr: else_p,
        ..
    } = ternary_paren.kind
    else {
        panic!("expected Ternary for `cond ? (a) : b => b`");
    };
    assert!(matches!(then_p.kind, ExprKind::Parenthesized(_)));
    assert!(matches!(else_p.kind, ExprKind::ArrowFunction(_)));

    // Explicitly parenthesized typed 0-arg arrow inside ternary still works.
    let ternary_grouped = parse_expr_ok("cond ? ((): int => 1) : () => 2");
    let ExprKind::Ternary {
        then_expr: then_g,
        else_expr: else_g,
        ..
    } = ternary_grouped.kind
    else {
        panic!("expected Ternary for parenthesized arrow inside ternary");
    };
    assert!(matches!(then_g.kind, ExprKind::Parenthesized(_)));
    assert!(matches!(else_g.kind, ExprKind::ArrowFunction(_)));

    // 2. Invalid return type on `(): <bad> => 1` reports the type error directly (not swallowed).
    let (_, ret_errs) = parse_expr("(): => 1");
    assert!(!ret_errs.is_empty());
    assert!(ret_errs[0].message().contains("found '=>'"));

    // 3. Floating-point literal overflow (`1e9999` -> non-finite f64) is rejected.
    let (_, float_errs) = parse_expr("1e9999");
    assert_eq!(float_errs.len(), 1);
    assert!(matches!(
        float_errs[0].kind(),
        ParseErrorKind::InvalidLiteral(_)
    ));

    // 4. Underscore-free numbers, unescaped strings, and string-keyed objects parse identically.
    let obj_lit = parse_expr_ok(r#"{ "host": "localhost", port: 8080, pi: 3.14 }"#);
    assert!(matches!(obj_lit.kind, ExprKind::Object(ref m) if m.len() == 3));

    // 5. `Checkpoint` rolls back `next_node_id`, preventing sparse gaps on speculative failure.
    let mut p_id = Parser::new("let x = 1");
    let _ = p_id.alloc_id();
    let cp = p_id.checkpoint();
    assert_eq!(p_id.alloc_id(), incolith_ast::NodeId::new(1));
    assert_eq!(p_id.alloc_id(), incolith_ast::NodeId::new(2));
    p_id.restore(cp);
    assert_eq!(p_id.alloc_id(), incolith_ast::NodeId::new(1));

    // `NodeId::DUMMY` exhaustion records a single diagnostic rather than silently reusing DUMMY.
    let mut p_max = Parser::with_offset("a", 0, u32::MAX - 1);
    assert_eq!(p_max.alloc_id(), incolith_ast::NodeId::new(u32::MAX - 1));
    assert_eq!(p_max.alloc_id(), incolith_ast::NodeId::DUMMY);
    assert_eq!(p_max.alloc_id(), incolith_ast::NodeId::DUMMY);
    assert_eq!(p_max.errors().len(), 1);

    // 6. Error messages render readable token symbols/labels instead of raw Rust enum names.
    let (_, diag_errs) = parse_expr("let");
    assert!(!diag_errs.is_empty());
    assert!(
        diag_errs[0].message().contains("found 'let'"),
        "expected readable token display, got: {}",
        diag_errs[0].message()
    );

    let mut brace_parser = Parser::new("function f {");
    let brace_err = brace_parser.parse_decl().unwrap_err();
    assert!(
        brace_err.message().contains("found '{'"),
        "expected readable brace token display, got: {}",
        brace_err.message()
    );
}

#[test]
fn test_member_arm_recovery_and_uniform_stmt_spans() {
    // 1. `enum` recovers per variant and preserves valid variants after errors.
    let enum_out = parse("enum Event {\n Click(123),\n Resize = ,\n Close\n}");
    assert_eq!(
        enum_out.errors.len(),
        2,
        "expected 2 errors inside broken enum, got: {:?}",
        enum_out.errors
    );
    let SourceElement::Decl(enum_decl) = &enum_out.program.elements[0] else {
        panic!("expected Decl");
    };
    let DeclKind::Enum(ed) = &enum_decl.kind else {
        panic!("expected EnumDecl");
    };
    assert_eq!(ed.variants.len(), 1);
    assert!(matches!(&ed.variants[0], EnumVariant::Value { name, .. } if name.as_str() == "Close"));

    // 2. `switch` expression recovers per arm (`case` / `default`) and keeps valid arms.
    let (sw_expr, sw_errs) =
        parse_expr("switch (code) {\n case 1 => ,\n case 2 => \"ok\",\n default => \"other\"\n}");
    assert_eq!(sw_errs.len(), 1, "expected 1 error: {:?}", sw_errs);
    let ExprKind::Switch { arms, .. } = sw_expr.kind else {
        panic!("expected Switch expr");
    };
    assert_eq!(arms.len(), 2);
    assert!(matches!(arms[1], SwitchExprArm::Default { .. }));

    // 3. Anonymous struct type uses `TypeKind::Error` on invalid field type and skips broken members.
    let mut ty_parser = Parser::new("{\n port: ,\n 123: int,\n host: string\n}");
    let anon_ty = ty_parser
        .parse_type()
        .expect("anonymous struct should recover per member");
    assert_eq!(
        ty_parser.errors().len(),
        2,
        "expected 2 errors inside anonymous struct, got: {:?}",
        ty_parser.errors()
    );
    let TypeKind::AnonymousStruct(members) = anon_ty.kind else {
        panic!("expected AnonymousStruct");
    };
    assert_eq!(members.len(), 2);
    let AnonymousStructMember::Field(port_f) = &members[0] else {
        panic!("expected port field");
    };
    assert_eq!(port_f.name.as_str(), "port");
    assert_eq!(port_f.ty.kind, TypeKind::Error);
    let AnonymousStructMember::Field(host_f) = &members[1] else {
        panic!("expected host field");
    };
    assert_eq!(host_f.name.as_str(), "host");

    // 4. Statement spans consistently exclude `;` and EOS recovery skip tokens (Option A).
    let semi_src = "{\n let x = 10;\n return 42;\n foo(x);\n}";
    let semi_block = parse_block_ok(semi_src);
    assert_eq!(
        &semi_src[semi_block.statements[0].span.start..semi_block.statements[0].span.end],
        "let x = 10"
    );
    assert_eq!(
        &semi_src[semi_block.statements[1].span.start..semi_block.statements[1].span.end],
        "return 42"
    );
    assert_eq!(
        &semi_src[semi_block.statements[2].span.start..semi_block.statements[2].span.end],
        "foo(x)"
    );

    let recover_src = "let x = 10 bad garbage\nlet y = 20";
    let recover_out = parse(recover_src);
    assert_eq!(recover_out.errors.len(), 1);
    assert_eq!(recover_out.program.elements.len(), 2);
    let span0 = recover_out.program.elements[0].span();
    assert_eq!(
        &recover_src[span0.start..span0.end],
        "let x = 10",
        "statement span must not swallow EOS-recovery tokens"
    );
}

#[test]
fn test_section_4_spec_alignments() {
    // 4.1 Object match pattern inside `switch`: `case { x: 0, y: let y, ...rest }:`
    let obj_switch = parse_stmt_ok(
        "switch (pt) {\n case { x: 0, y: let y, const w, ...rest }: return y\n default: return 0\n}",
    );
    let StmtKind::Switch(sw_obj) = obj_switch.kind else {
        panic!("expected Switch");
    };
    let SwitchCase::Case { pattern, .. } = &sw_obj.cases[0] else {
        panic!("expected Case");
    };
    assert!(matches!(pattern.kind, PatternKind::Object(ref props) if props.len() == 4));

    // 4.2 Unit literal pattern `()` inside `Ok(())`
    let unit_switch =
        parse_stmt_ok("switch (res) {\n case Ok(()): return 1\n case Err(_): return 0\n}");
    let StmtKind::Switch(sw_unit) = unit_switch.kind else {
        panic!("expected Switch");
    };
    let SwitchCase::Case {
        pattern: ok_pat, ..
    } = &sw_unit.cases[0]
    else {
        panic!("expected Case");
    };
    let PatternKind::Variant { payload, .. } = &ok_pat.kind else {
        panic!("expected Variant pattern");
    };
    assert_eq!(payload.len(), 1);
    assert!(matches!(
        payload[0].kind,
        PatternKind::Literal(ref lp) if lp.literal.kind == LiteralKind::Unit
    ));

    // 4.4 `isize` (signed) is distinct from `size_t` / `usize` (unsigned)
    assert_eq!(
        parse_type_ok("isize").kind,
        TypeKind::Predefined(PredefinedType::Isize)
    );
    assert_eq!(
        parse_type_ok("size_t").kind,
        TypeKind::Predefined(PredefinedType::SizeT)
    );
    assert_eq!(
        parse_type_ok("usize").kind,
        TypeKind::Predefined(PredefinedType::SizeT)
    );

    // 4.5 Struct `implements` is allowed; `extends` emits a dedicated diagnostic and recovers.
    let ok_struct = parse("struct Point implements Printable, Eq { x: int }");
    assert!(!ok_struct.has_errors(), "{:?}", ok_struct.errors);
    let SourceElement::Decl(sd_ok) = &ok_struct.program.elements[0] else {
        panic!("expected Decl");
    };
    let DeclKind::Struct(s_ok) = &sd_ok.kind else {
        panic!("expected StructDecl");
    };
    assert_eq!(s_ok.implements.len(), 2);

    let bad_struct = parse("struct Sub extends Base implements Printable { x: int }");
    assert_eq!(bad_struct.errors.len(), 1);
    assert!(bad_struct.errors[0].message().contains("extends"));
    assert!(bad_struct.errors[0]
        .hint()
        .is_some_and(|h| h.contains("implements")));
    let SourceElement::Decl(sd_bad) = &bad_struct.program.elements[0] else {
        panic!("expected recovered StructDecl");
    };
    let DeclKind::Struct(s_bad) = &sd_bad.kind else {
        panic!("expected StructDecl");
    };
    assert_eq!(s_bad.implements.len(), 1);
    assert_eq!(s_bad.members.len(), 1);
}

#[test]
fn test_is_as_ternary_with_nested_optional_and_same_line_switch_case() {
    // 1. Optional types inside a ternary `then` branch must not prevent the outer `?` from
    //    being recognized as the ternary operator.
    for src in [
        "x is int ? y is int? + 1 : 0",
        "x is int ? y as int? * 2 : 0",
        "x is int ? y as int?[] : []",
        "x is int ? y is Box<int>? + 1 : 0",
    ] {
        let expr = parse_expr_ok(src);
        let ExprKind::Ternary { condition, .. } = expr.kind else {
            panic!("expected Ternary for `{src}`");
        };
        assert!(matches!(
            condition.kind,
            ExprKind::TypeTest { ref ty, .. } if ty.kind == TypeKind::Predefined(PredefinedType::Int)
        ));
    }

    // 2. Nested `is` ternaries and mixed optional + definite inner ternaries.
    let nested_is = parse_expr_ok("x is int ? y is int ? 1 : 2 : 3");
    let ExprKind::Ternary { then_expr, .. } = nested_is.kind else {
        panic!("expected outer Ternary");
    };
    assert!(matches!(then_expr.kind, ExprKind::Ternary { .. }));

    let nested_opt_in_double = parse_expr_ok("flag ? x is int ? y is int? + 1 : 2 : 0");
    let ExprKind::Ternary {
        then_expr: mid_t, ..
    } = nested_opt_in_double.kind
    else {
        panic!("expected outer Ternary");
    };
    assert!(matches!(mid_t.kind, ExprKind::Ternary { .. }));

    let opt_plus_definite_ternary = parse_expr_ok("flag ? x is int? + a ? 1 : 2 : 0");
    let ExprKind::Ternary {
        then_expr: inner_t, ..
    } = opt_plus_definite_ternary.kind
    else {
        panic!("expected outer Ternary");
    };
    let ExprKind::Ternary {
        condition: inner_cond,
        ..
    } = inner_t.kind
    else {
        panic!("expected inner Ternary after `x is int? + a`");
    };
    assert!(matches!(
        inner_cond.kind,
        ExprKind::Binary {
            op: BinaryOp::Add,
            ref left,
            ..
        } if matches!(left.kind, ExprKind::TypeTest { ref ty, .. } if matches!(ty.kind, TypeKind::Optional(_)))
    ));

    // 3. Same-line `case` following a `when` guard with `T? + 1` must stop ternary lookahead.
    let same_line_sw = parse_stmt_ok("switch (v) { case n when n is int? + 1: case 2: break }");
    let StmtKind::Switch(sw) = same_line_sw.kind else {
        panic!("expected Switch");
    };
    assert_eq!(sw.cases.len(), 2);
}

#[test]
fn test_async_arrow_grammar_alignment_and_nested_tuple_object_defaults() {
    // 1. `async` single-identifier arrow without parens cannot have a `: returnType` annotation.
    let ok_async_single = parse_expr_ok("async x => await x");
    assert!(matches!(ok_async_single.kind, ExprKind::ArrowFunction(_)));

    let ok_async_paren = parse_expr_ok("async (x): int => await x");
    assert!(matches!(ok_async_paren.kind, ExprKind::ArrowFunction(_)));

    let (_, bad_async_errs) = parse_expr("async x: int => x");
    assert!(
        !bad_async_errs.is_empty(),
        "expected syntax error for `async x: int => x`"
    );

    // 2. Nested object defaults inside tuple destructuring bindings propagate `allow_defaults`.
    let nested_obj = parse_stmt_ok("let [a, { x: { y = 1 } }] = v");
    assert!(matches!(nested_obj.kind, StmtKind::Variable(_)));

    let nested_tuple_obj = parse_stmt_ok("let [a, { x: [{ y = 1 }] }] = v");
    assert!(matches!(nested_tuple_obj.kind, StmtKind::Variable(_)));

    // `switch` match patterns still disallow `= expr` defaults inside nested object patterns.
    let mut bad_switch_pat = Parser::new("switch (v) { case { x: { y = 1 } }: break }");
    let _ = bad_switch_pat.parse_stmt();
    assert!(
        !bad_switch_pat.errors().is_empty(),
        "switch match pattern must reject default value `= 1`"
    );
}

#[test]
fn test_new_newline_generic_arrow_switch_expr_grouping_and_span_consistency() {
    use incolith_lexer::Token;
    use incolith_parse::TokenStream;

    // 1. `new Foo` followed by a newline `<T>(x: T) => x` splits into two statements.
    let block = parse_block_ok("{\n let a = new Foo\n<T>(x: T) => x\n}");
    assert_eq!(block.statements.len(), 2);
    assert!(matches!(block.statements[0].kind, StmtKind::Variable(_)));
    assert!(matches!(
        block.statements[1].kind,
        StmtKind::Expr(Expr {
            kind: ExprKind::ArrowFunction(_),
            ..
        })
    ));

    // Inside grouping parens, multiline `new Foo\n<int>(1)` continues as a generic `new`.
    let grouped_new = parse_expr_ok("(new Foo\n<int>(1))");
    assert!(matches!(
        grouped_new.kind,
        ExprKind::Parenthesized(ref inner)
            if matches!(inner.kind, ExprKind::New { type_arguments: Some(_), args: Some(_), .. })
    ));

    // 2. `switch` expression arms permit multiline continuations inside `{ ... }`.
    let multiline_sw = parse_expr_ok("switch (x) {\n case 1 => a\n + b,\n default => 0\n}");
    let ExprKind::Switch { arms, .. } = multiline_sw.kind else {
        panic!("expected Switch expression");
    };
    assert_eq!(arms.len(), 2);
    assert!(matches!(
        &arms[0],
        SwitchExprArm::Case { body, .. }
            if matches!(body.kind, ExprKind::Binary { op: BinaryOp::Add, .. })
    ));

    // 3. Compound statement spans exclude trailing `;` of braceless single-statement bodies.
    for (src, expected) in [
        ("if (c) x = 1;", "if (c) x = 1"),
        ("if (c) x = 1; else y = 2;", "if (c) x = 1; else y = 2"),
        ("while (c) x = 1;", "while (c) x = 1"),
        ("for (;;) x = 1;", "for (;;) x = 1"),
        (
            "for (let item of arr) work(item);",
            "for (let item of arr) work(item)",
        ),
        ("defer free(p);", "defer free(p)"),
        ("lbl: x = 1;", "lbl: x = 1"),
    ] {
        let stmt = parse_stmt_ok(src);
        assert_eq!(
            &src[stmt.span.start..stmt.span.end],
            expected,
            "span mismatch for `{src}`"
        );
    }

    // 4. Recovered anonymous struct member span excludes trailing `,`.
    let anon_src = "{ port: , host: string }";
    let mut ty_parser = Parser::new(anon_src);
    let anon_ty = ty_parser.parse_type().expect("should recover");
    let TypeKind::AnonymousStruct(members) = anon_ty.kind else {
        panic!("expected AnonymousStruct");
    };
    let port_span = members[0].span();
    assert_eq!(&anon_src[port_span.start..port_span.end], "port:");

    // 5. `eat_generic_gt` does not panic on synthetic zero-width compound tokens.
    let zero_gt = Token::new(TokenKind::ShiftRight, Span::new(0, 0), false);
    let mut stream = TokenStream::from_tokens("", vec![zero_gt]);
    assert_eq!(stream.eat_generic_gt(), Some(Span::new(0, 0)));
    assert_eq!(stream.current().kind, TokenKind::GreaterThan);
}

#[test]
fn test_switch_expr_when_guard_arrow_disambiguation() {
    // 1. Top-level `=>` terminates `switch` expression `when` guards instead of starting
    //    an arrow function or non-generic function type.
    for src in [
        "switch (x) { case y when flag => 1, default => 0 }",
        "switch (x) { case y when a && flag => 1, default => 0 }",
        "switch (x) { case y when (flag) => 1, default => 0 }",
        "switch (x) { case y when () => 1, default => 0 }",
        "switch (x) { case y when y is (int) => 1, default => 0 }",
        "switch (x) { case y when y as (bool) => 1, default => 0 }",
        "switch (x) { case y when cond ? a : b => 1, default => 0 }",
    ] {
        let expr = parse_expr_ok(src);
        let ExprKind::Switch { arms, .. } = expr.kind else {
            panic!("expected Switch expression for `{src}`");
        };
        assert_eq!(arms.len(), 2, "expected 2 arms for `{src}`");
        assert!(matches!(
            &arms[0],
            SwitchExprArm::Case { guard: Some(_), .. }
        ));
    }

    // 2. Arrow functions and function types inside delimited sub-expressions of `when` guards
    //    continue to parse normally.
    for src in [
        r#"switch (x) { case arr when arr.some(v => v > 0) => "pos", default => "none" }"#,
        r#"switch (x) { case f when f is ((int) => bool) => "fn", default => "other" }"#,
        r#"switch (x) { case b when b is Box<(int) => void> => "box", default => "other" }"#,
        r#"switch (x) { case y when (v => v > 0)(y) => "ok", default => "no" }"#,
    ] {
        let expr = parse_expr_ok(src);
        let ExprKind::Switch { arms, .. } = expr.kind else {
            panic!("expected Switch expression for `{src}`");
        };
        assert_eq!(arms.len(), 2, "expected 2 arms for `{src}`");
        assert!(matches!(
            &arms[0],
            SwitchExprArm::Case { guard: Some(_), .. }
        ));
    }
}

/// Verifies `readonly T[]` prefix precedence and disambiguation inside function type parameters.
#[test]
fn test_readonly_array_type_and_function_param_disambiguation() {
    let parse_ty = |src: &str| -> Type {
        let mut parser = Parser::new(src);
        let ty = parser.parse_type().expect("type should parse");
        assert!(
            parser.errors().is_empty(),
            "unexpected errors for `{src}`: {:?}",
            parser.errors()
        );
        assert!(parser.is_eof(), "expected EOF after `{src}`");
        ty
    };

    // `readonly int[]` -> Readonly(DynamicArray(Predefined(Int)))
    let t1 = parse_ty("readonly int[]");
    assert!(matches!(
        t1.kind,
        TypeKind::Readonly(ref inner)
            if matches!(inner.kind, TypeKind::DynamicArray(ref elem) if elem.kind == TypeKind::Predefined(PredefinedType::Int))
    ));

    // `readonly int?[]` -> Readonly(DynamicArray(Optional(Int)))
    let t2 = parse_ty("readonly int?[]");
    assert!(matches!(
        t2.kind,
        TypeKind::Readonly(ref inner)
            if matches!(inner.kind, TypeKind::DynamicArray(ref elem) if matches!(elem.kind, TypeKind::Optional(_)))
    ));

    // `(readonly int[])?` -> Optional(Parenthesized(Readonly(DynamicArray(Int))))
    let t3 = parse_ty("(readonly int[])?");
    assert!(matches!(
        t3.kind,
        TypeKind::Optional(ref inner)
            if matches!(inner.kind, TypeKind::Parenthesized(ref p) if matches!(p.kind, TypeKind::Readonly(_)))
    ));

    // `(readonly int[]) => void` and `(readonly Point[]) => void`: `readonly` is part of the unnamed type.
    for src in ["(readonly int[]) => void", "(readonly Point[]) => void"] {
        let ty = parse_ty(src);
        let TypeKind::Function(fn_ty) = ty.kind else {
            panic!("expected Function type for `{src}`");
        };
        assert_eq!(fn_ty.params.len(), 1);
        assert!(fn_ty.params[0].name.is_none());
        assert!(!fn_ty.params[0].is_readonly);
        assert!(matches!(fn_ty.params[0].ty.kind, TypeKind::Readonly(_)));
    }

    // `(readonly x: int) => void` and `(readonly x: readonly int[]) => void`: `readonly` is a param modifier.
    let named_ro = parse_ty("(readonly x: int) => void");
    let TypeKind::Function(named_fn) = named_ro.kind else {
        panic!("expected Function type");
    };
    assert_eq!(named_fn.params[0].name.as_ref().unwrap().as_str(), "x");
    assert!(named_fn.params[0].is_readonly);
    assert_eq!(
        named_fn.params[0].ty.kind,
        TypeKind::Predefined(PredefinedType::Int)
    );

    let combined_ro = parse_ty("(readonly x: readonly int[]) => void");
    let TypeKind::Function(combined_fn) = combined_ro.kind else {
        panic!("expected Function type");
    };
    assert_eq!(combined_fn.params[0].name.as_ref().unwrap().as_str(), "x");
    assert!(combined_fn.params[0].is_readonly);
    assert!(matches!(
        combined_fn.params[0].ty.kind,
        TypeKind::Readonly(_)
    ));
}
