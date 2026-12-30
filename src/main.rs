use std::env;
use std::fs;
use std::path::{Path, PathBuf};
use std::process::{Command, ExitCode};

use verum::codegen::emit_c;
use verum::lexer::tokenize;
use verum::macros::expand_program;
use verum::parser::parse;
use verum::span::Span;
use verum::typeck::check_program;
use verum::verify::verify_program;

fn main() -> ExitCode {
	match run() {
		Ok(()) => ExitCode::SUCCESS,
		Err(msg) => {
			eprintln!("{msg}");
			ExitCode::FAILURE
		}
	}
}

fn run() -> Result<(), String> {
	let args: Vec<String> = env::args().skip(1).collect();
	if args.is_empty() || args.iter().any(|a| a == "-h" || a == "--help") {
		println!("usage: verumc <input.vr> [-o <output>] [--emit-c]");
		return if args.is_empty() {
			Err("error: missing input file".to_string())
		} else {
			Ok(())
		};
	}

	let mut input_path: Option<PathBuf> = None;
	let mut output_path: Option<PathBuf> = None;
	let mut emit_c_only = false;

	let mut i = 0;
	while i < args.len() {
		match args[i].as_str() {
			"--emit-c" => {
				emit_c_only = true;
				i += 1;
			}
			"-o" => {
				i += 1;
				let out = args
					.get(i)
					.ok_or_else(|| "error: `-o` requires a path argument".to_string())?;
				output_path = Some(PathBuf::from(out));
				i += 1;
			}
			flag if flag.starts_with('-') => {
				return Err(format!("error: unknown flag `{flag}`"));
			}
			path => {
				if input_path.is_some() {
					return Err(format!("error: unexpected extra input `{path}`"));
				}
				input_path = Some(PathBuf::from(path));
				i += 1;
			}
		}
	}

	let input = input_path.ok_or_else(|| "error: missing input `.vr` file".to_string())?;
	let src = fs::read_to_string(&input)
		.map_err(|e| format!("error: failed to read `{}`: {e}", input.display()))?;
	let input_name = input.display().to_string();

	let tokens =
		tokenize(&src).map_err(|e| format_diag(&input_name, &src, e.span, &e.message, None))?;
	let ast =
		parse(&tokens).map_err(|e| format_diag(&input_name, &src, e.span, &e.message, None))?;
	let expanded = expand_program(ast)
		.map_err(|e| format_diag(&input_name, &src, e.span, &e.message, None))?;
	check_program(&expanded)
		.map_err(|e| format_diag(&input_name, &src, e.span, &e.message, None))?;
	verify_program(&expanded).map_err(|e| {
		format_diag(
			&input_name,
			&src,
			e.span,
			&e.message,
			e.counterexample.as_deref(),
		)
	})?;

	let c_src = emit_c(&expanded);

	if emit_c_only {
		if let Some(out) = output_path {
			fs::write(&out, &c_src)
				.map_err(|e| format!("error: failed to write `{}`: {e}", out.display()))?;
		} else {
			print!("{c_src}");
		}
		return Ok(());
	}

	let out_bin = output_path.unwrap_or_else(|| default_output_bin(&input));
	let tmp_c = env::temp_dir().join(format!("verumc_{}.c", std::process::id()));
	fs::write(&tmp_c, &c_src).map_err(|e| format!("error: failed to write temp C file: {e}"))?;

	let status = Command::new("cc")
		.args(["-std=c11", "-Wall", "-Wextra", "-Werror"])
		.arg(&tmp_c)
		.arg("-o")
		.arg(&out_bin)
		.status();

	let _ = fs::remove_file(&tmp_c);

	let status = status.map_err(|e| format!("error: failed to invoke `cc`: {e}"))?;
	if !status.success() {
		return Err(format!("error: `cc` failed with status {status}"));
	}

	Ok(())
}

fn default_output_bin(input: &Path) -> PathBuf {
	input
		.file_stem()
		.map(PathBuf::from)
		.unwrap_or_else(|| PathBuf::from("a.out"))
}

fn format_diag(
	filename: &str,
	src: &str,
	span: Span,
	message: &str,
	counterexample: Option<&str>,
) -> String {
	let (line, col) = byte_offset_to_line_col(src, span.start);
	let mut out = format!(
		"{filename}:{line}:{col} (bytes {}..{}): {message}",
		span.start, span.end
	);
	if let Some(model) = counterexample {
		out.push_str("\ncounterexample:\n");
		out.push_str(model);
	}
	out
}

fn byte_offset_to_line_col(src: &str, offset: usize) -> (usize, usize) {
	let clamped = offset.min(src.len());
	let prefix = &src[..clamped];
	let line = prefix.bytes().filter(|&b| b == b'\n').count() + 1;
	let col = prefix
		.rsplit('\n')
		.next()
		.map_or(1, |s| s.chars().count() + 1);
	(line, col)
}
