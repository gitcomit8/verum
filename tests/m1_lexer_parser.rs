use verum::lexer::{TokenKind, tokenize};
use verum::parser::parse;

const CLAMP_VR: &str = r#"macro max_of(a, b) {
	if (a > b) { a } else { b }
}

[]i64 alloc_clamped(*Arena arena, usize len, i64 val, i64 limit)
	requires(len > 0)
	requires(limit >= 0)
	ensures(result.len == len)
{
	[]i64 buf = arena.alloc(i64, len);
	i64 clamped = if (val > limit) { limit } else { val };

	usize i = 0;
	while (i < len)
		invariant(i <= len)
	{
		buf[i] = max_of!(clamped, 0);
		i = i + 1;
	}

	buf
}
"#;

#[test]
fn parse_canonical_clamp_vr() {
	let tokens = tokenize(CLAMP_VR).expect("clamp.vr should lex cleanly");
	assert_eq!(tokens.last().map(|t| &t.kind), Some(&TokenKind::Eof));

	let program = parse(&tokens).expect("clamp.vr should parse cleanly");
	let expected_sexpr = concat!(
		"(program ",
		"(macro max_of (a b) (block (if (> a b) (block a) (block b)))) ",
		"(fn alloc_clamped (slice i64) ",
		"((param (ptr Arena) arena) (param usize len) (param i64 val) (param i64 limit)) ",
		"(requires (> len 0)) ",
		"(requires (>= limit 0)) ",
		"(ensures (== (field result len) len)) ",
		"(block ",
		"(var (slice i64) buf (call (field arena alloc) (type i64) len)) ",
		"(var i64 clamped (if (> val limit) (block limit) (block val))) ",
		"(var usize i 0) ",
		"(while (< i len) ((invariant (<= i len))) ",
		"(block (assign (index buf i) (macro-call max_of clamped 0)) (assign i (+ i 1)))) ",
		"buf)))",
	);
	assert_eq!(program.to_sexpr(), expected_sexpr);

	// Verify AST structure directly:
	// 1. Contracts attached to FnDecl and WhileStmt
	// 2. Unexpanded MacroCall node inside while body
	// 3. Implicit tail return `buf` on FnDecl.body.tail (not Stmt::Expr)
	let verum::ast::Item::Fn(func) = &program.items[1] else {
		panic!("expected Fn item");
	};
	assert_eq!(func.contracts.len(), 3);
	assert_eq!(func.contracts[0].kind, verum::ast::ContractKind::Requires);
	assert_eq!(func.contracts[1].kind, verum::ast::ContractKind::Requires);
	assert_eq!(func.contracts[2].kind, verum::ast::ContractKind::Ensures);

	let verum::ast::Stmt::While(while_stmt) = &func.body.stmts[3] else {
		panic!("expected While statement");
	};
	assert_eq!(while_stmt.invariants.len(), 1);

	let verum::ast::Stmt::Assign(assign) = &while_stmt.body.stmts[0] else {
		panic!("expected Assign statement");
	};
	assert!(matches!(
		&assign.value.kind,
		verum::ast::ExprKind::MacroCall { name, args }
			if name.name == "max_of" && args.len() == 2
	));

	let tail = func.body.tail.as_deref().expect("expected tail expression");
	assert!(matches!(&tail.kind, verum::ast::ExprKind::Var(v) if v == "buf"));
}

#[test]
fn pratt_operator_precedence_and_associativity() {
	let src = r#"bool check(i64 a, i64 b, i64 c) {
	a + b * c == 10 && !false || a - b - c < 0
}
"#;
	let tokens = tokenize(src).unwrap();
	let program = parse(&tokens).unwrap();
	assert_eq!(
		program.to_sexpr(),
		"(program (fn check bool ((param i64 a) (param i64 b) (param i64 c)) (block (|| (&& (== (+ a (* b c)) 10) (! false)) (< (- (- a b) c) 0)))))"
	);
}

#[test]
fn pointer_deref_vs_pointer_var_decl() {
	let src = r#"void swap(*i64 a, *i64 b) {
	i64 tmp = *a;
	*a = *b;
	*b = tmp;
}
"#;
	let tokens = tokenize(src).unwrap();
	let program = parse(&tokens).unwrap();
	assert_eq!(
		program.to_sexpr(),
		"(program (fn swap void ((param (ptr i64) a) (param (ptr i64) b)) (block (var i64 tmp (* a)) (assign (* a) (* b)) (assign (* b) tmp))))"
	);
}

#[test]
fn utf8_comments_and_spans() {
	let src = "// café π\n/* outer /* nested λ */ */ i64 x = 0x1_0;";
	let tokens = tokenize(src).unwrap();
	assert_eq!(tokens[0].kind, TokenKind::KwI64);
	let i64_start = src.find("i64").unwrap();
	assert_eq!(tokens[0].span.start, i64_start);
	assert_eq!(tokens[0].span.end, i64_start + 3);
	assert_eq!(tokens[3].kind, TokenKind::Int(16));
}

#[test]
fn negative_unterminated_block_comment() {
	let err = tokenize("/* unterminated").unwrap_err();
	assert!(err.message.contains("unterminated block comment"));
	assert_eq!(err.span.start, 0);
}

#[test]
fn negative_unexpected_character() {
	let err = tokenize("i64 x = @;").unwrap_err();
	assert!(err.message.contains("unexpected character"));
	assert_eq!(err.span.start, 8);
	assert_eq!(err.span.end, 9);
}

#[test]
fn negative_missing_semicolon() {
	let tokens = tokenize("void f() { i64 x = 1 }").unwrap();
	let err = parse(&tokens).unwrap_err();
	assert!(err.message.contains("expected `;`"));
}

#[test]
fn negative_invalid_assignment_target() {
	let tokens = tokenize("void f() { 1 + 2 = 3; }").unwrap();
	let err = parse(&tokens).unwrap_err();
	assert!(err.message.contains("invalid assignment target"));
}

#[test]
fn negative_unterminated_block() {
	let tokens = tokenize("void f() { i64 x = 1;").unwrap();
	let err = parse(&tokens).unwrap_err();
	assert!(err.message.contains("unterminated block"));
}

#[test]
fn negative_malformed_macro_call() {
	let tokens = tokenize("void f() { max_of! 1; }").unwrap();
	let err = parse(&tokens).unwrap_err();
	assert!(err.message.contains("expected `(`"));
}
