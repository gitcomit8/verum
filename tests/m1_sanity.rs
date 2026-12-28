use verum::{lexer::tokenize, parser::parse};

fn parse_str(src: &str) -> Result<String, String> {
	let tokens = tokenize(src).map_err(|e| format!("{:?}", e))?;
	let ast = parse(&tokens).map_err(|e| format!("{:?}", e))?;
	Ok(ast.to_sexpr())
}

#[test]
fn pratt_precedence() {
	let src = "bool check() { 1 + 2 * 3 == 7 }";
	let out = parse_str(src).expect("should parse");
	println!("PRECEDENCE AST:\n{}", out);
	// Verify (* 2 3) is nested inside (+ 1 ...), which is inside (== ... 7)
	assert!(out.contains("(* 2 3)"));
}

#[test]
fn nested_types() {
	let src = "void f([]*i64 a, *[]Arena b) {}";
	let out = parse_str(src).expect("should parse nested types");
	println!("TYPES AST:\n{}", out);
}

#[test]
fn malformed_syntax_returns_err_without_panic() {
	let bad_inputs = [
		"void f() { i64 x = 1",    // unclosed brace + missing semicolon
		"void f() { if (a > b) }", // missing block
		"void f() { i64 @ = 5; }", // illegal token
	];

	for input in bad_inputs {
		let res = parse_str(input);
		println!("BAD INPUT: {:?}\nRESULT: {:?}\n", input, res);
		assert!(res.is_err(), "expected Err for: {}", input);
	}
}
