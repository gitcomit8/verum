use verum::lexer::tokenize;
use verum::macros::expand_program;
use verum::parser::parse;
use verum::typeck::check_program;
use verum::verify::{FnSmtReport, VerifyError, verify_program};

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

fn run_pipeline(src: &str) -> Result<Vec<FnSmtReport>, VerifyError> {
	let tokens = tokenize(src).expect("lex should succeed");
	let ast = parse(&tokens).expect("parse should succeed");
	let expanded = expand_program(ast).expect("macro expand should succeed");
	check_program(&expanded).expect("typeck should succeed");
	verify_program(&expanded)
}

#[test]
fn verify_canonical_clamp_vr() {
	let reports = run_pipeline(CLAMP_VR).expect("clamp.vr should verify cleanly");
	assert_eq!(reports.len(), 1);
	assert_eq!(reports[0].fn_name, "alloc_clamped");
	println!("=== CLAMP.VR SMT-LIB2 ===\n{}", reports[0].smt_script);
}

#[test]
fn reject_out_of_bounds_off_by_one() {
	let bad_oob = CLAMP_VR.replace("while (i < len)", "while (i <= len)");
	let err = run_pipeline(&bad_oob).unwrap_err();
	assert!(err.message.contains("slice index bounds check"));
	let model = err
		.counterexample
		.as_ref()
		.expect("Z3 should produce a counterexample model");
	println!("=== OOB COUNTEREXAMPLE ===\n{model}");
}

#[test]
fn reject_postcondition_failure() {
	let bad_post = CLAMP_VR.replace(
		"ensures(result.len == len)",
		"ensures(result.len == len + 1)",
	);
	let err = run_pipeline(&bad_post).unwrap_err();
	assert!(err.message.contains("postcondition"));
	assert!(err.counterexample.is_some());
}

#[test]
fn reject_broken_loop_invariant() {
	let bad_inv = CLAMP_VR.replace("invariant(i <= len)", "invariant(i < len)");
	let err = run_pipeline(&bad_inv).unwrap_err();
	assert!(err.message.contains("loop invariant"));
	assert!(err.counterexample.is_some());
}
