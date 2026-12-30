use std::fs;
use std::process::Command;

use verum::codegen::emit_c;
use verum::lexer::tokenize;
use verum::macros::expand_program;
use verum::parser::parse;
use verum::typeck::check_program;
use verum::verify::verify_program;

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
fn end_to_end_clamp_vr_c11_compile_and_run() {
	let tokens = tokenize(CLAMP_VR).expect("lex should succeed");
	let ast = parse(&tokens).expect("parse should succeed");
	let expanded = expand_program(ast).expect("macro expand should succeed");
	check_program(&expanded).expect("typeck should succeed");
	verify_program(&expanded).expect("verify should succeed");
	let c_code = emit_c(&expanded);

	println!("=== GENERATED C11 FOR CLAMP.VR ===\n{c_code}");

	let harness = r#"
int main(void) {
	uint8_t backing[1024];
	Arena arena;
	verum_arena_init(&arena, backing, sizeof(backing));

	Slice_i64 res = alloc_clamped(&arena, 5, 42, 10);
	if (res.len != 5) {
		fprintf(stderr, "unexpected len: %zu\n", res.len);
		return 1;
	}
	for (size_t i = 0; i < res.len; i++) {
		if (res.ptr[i] != 10) {
			fprintf(stderr, "unexpected res[%zu] = %lld\n", i, (long long)res.ptr[i]);
			return 2;
		}
	}
	printf("alloc_clamped verified at runtime: len=%zu, all elements=10\n", res.len);
	return 0;
}
"#;

	let full_c = format!("{c_code}\n{harness}");
	let tmp_dir = std::env::temp_dir();
	let c_path = tmp_dir.join("verum_m5_clamp_test.c");
	let bin_path = tmp_dir.join("verum_m5_clamp_test");

	fs::write(&c_path, full_c).expect("write temp C file");

	let cc_out = Command::new("cc")
		.args(["-std=c11", "-pedantic", "-Wall", "-Wextra", "-Werror"])
		.arg(&c_path)
		.arg("-o")
		.arg(&bin_path)
		.output()
		.expect("invoke cc");
	let _ = fs::remove_file(&c_path);

	assert!(
		cc_out.status.success(),
		"cc failed:\n{}",
		String::from_utf8_lossy(&cc_out.stderr)
	);

	let run_out = Command::new(&bin_path).output().expect("run binary");
	let _ = fs::remove_file(&bin_path);

	let stdout = String::from_utf8_lossy(&run_out.stdout);
	println!("=== NATIVE BINARY OUTPUT ===\n{stdout}");
	assert!(
		run_out.status.success(),
		"native binary failed with {}: {}",
		run_out.status,
		String::from_utf8_lossy(&run_out.stderr)
	);
	assert!(stdout.contains("len=5, all elements=10"));
}

#[test]
fn cli_refuses_to_emit_c_when_verification_fails() {
	let bad_vr = CLAMP_VR.replace("while (i < len)", "while (i <= len)");
	let tmp_vr = std::env::temp_dir().join("verum_m5_bad_clamp.vr");
	fs::write(&tmp_vr, bad_vr).expect("write temp bad vr");

	let verumc = env!("CARGO_BIN_EXE_verumc");
	let out = Command::new(verumc)
		.arg(&tmp_vr)
		.arg("--emit-c")
		.output()
		.expect("invoke verumc");
	let _ = fs::remove_file(&tmp_vr);

	assert!(!out.status.success(), "verumc should fail on OOB clamp.vr");
	assert!(
		out.stdout.is_empty(),
		"verumc must not emit C when verification fails"
	);
	let stderr = String::from_utf8_lossy(&out.stderr);
	assert!(stderr.contains("slice index bounds check"));
	assert!(stderr.contains("counterexample:"));
}
