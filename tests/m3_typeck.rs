use verum::lexer::tokenize;
use verum::macros::expand_program;
use verum::parser::parse;
use verum::typeck::{TypeError, check_program};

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

fn typecheck_src(src: &str) -> Result<(), TypeError> {
	let tokens = tokenize(src).expect("lex should succeed");
	let ast = parse(&tokens).expect("parse should succeed");
	let expanded = expand_program(ast).expect("macro expand should succeed");
	check_program(&expanded)
}

#[test]
fn typecheck_canonical_clamp_vr() {
	typecheck_src(CLAMP_VR).expect("clamp.vr should type-check cleanly");
}

#[test]
fn reject_type_mismatch_bool_to_i64() {
	let src = "void f() { i64 x = true; }";
	let err = typecheck_src(src).unwrap_err();
	assert!(err.message.contains("expected `i64`, found `bool`"));
	let start = src.find("true").unwrap();
	assert_eq!(err.span.start, start);
}

#[test]
fn reject_implicit_i64_usize_coercion() {
	let src = "usize f(i64 x) { x }";
	let err = typecheck_src(src).unwrap_err();
	assert!(err.message.contains("returns `i64`, expected `usize`"));

	let src2 = "i64 g(i64 a, usize b) { a + b }";
	let err2 = typecheck_src(src2).unwrap_err();
	assert!(
		err2.message
			.contains("mismatched operand types: `i64` and `usize`")
	);
}

#[test]
fn reject_if_else_branch_type_mismatch() {
	let src = "i64 f(bool c) { if (c) { 1 } else { false } }";
	let err = typecheck_src(src).unwrap_err();
	assert!(err.message.contains("incompatible types: `i64` vs `bool`"));
}

#[test]
fn reject_non_bool_requires_and_invariant() {
	let src_req = "void f(i64 n) requires(n + 1) {}";
	let err_req = typecheck_src(src_req).unwrap_err();
	assert!(err_req.message.contains("expected `bool`, found `i64`"));

	let src_inv = "void f(usize n) { usize i = 0; while (i < n) invariant(i) { i = i + 1; } }";
	let err_inv = typecheck_src(src_inv).unwrap_err();
	assert!(err_inv.message.contains("expected `bool`, found `usize`"));
}

#[test]
fn reject_invalid_result_usage_in_ensures() {
	let src = "i64 f(i64 x) ensures(result.len == 0) { x }";
	let err = typecheck_src(src).unwrap_err();
	assert!(err.message.contains("no field `len` on type `i64`"));

	let src_req = "i64 g(i64 x) requires(result > 0) { x }";
	let err_req = typecheck_src(src_req).unwrap_err();
	assert!(err_req.message.contains("undefined variable `result`"));
}

#[test]
fn reject_undefined_identifier_and_duplicate_decl() {
	let src_undef = "i64 f() { y }";
	let err_undef = typecheck_src(src_undef).unwrap_err();
	assert!(err_undef.message.contains("undefined variable `y`"));
	assert_eq!(err_undef.span.start, src_undef.find('y').unwrap());

	let src_dup = "void f() { i64 x = 1; i64 x = 2; }";
	let err_dup = typecheck_src(src_dup).unwrap_err();
	assert!(err_dup.message.contains("duplicate declaration of `x`"));
}

#[test]
fn reject_local_arena_escape_on_return() {
	let src = r#"
[]i64 bad_escape(*Arena outer, usize len) {
	Arena local = *outer;
	[]i64 leaked = local.alloc(i64, len);
	leaked
}
"#;
	let err = typecheck_src(src).unwrap_err();
	assert!(err.message.contains("local Arena"));
	assert!(err.message.contains("escapes"));
}

#[test]
fn reject_local_arena_escape_to_outer_scope() {
	let src = r#"
void bad_inner_escape(*Arena outer, usize len) {
	[]i64 outer_slice = outer.alloc(i64, len);
	if (len > 0) {
		Arena local = *outer;
		outer_slice = local.alloc(i64, len);
	}
}
"#;
	let err = typecheck_src(src).unwrap_err();
	assert!(err.message.contains("escapes its lexical scope"));
}
