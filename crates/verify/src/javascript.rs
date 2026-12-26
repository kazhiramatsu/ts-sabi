//! Capture the compiler's ESNext output without evaluating the module.
use super::{compiler, output_text, program, Result};
use std::{ffi::OsString, fs, io::Write, path::Path, process::Command};

#[derive(Debug, Clone, Copy, PartialEq, Eq)]
pub(super) enum Target<'a> {
    Off,
    Verify,
    Save(&'a Path),
    Match(&'a Path),
}

#[derive(Debug, Clone, Copy, PartialEq, Eq)]
pub(crate) enum Runtime {
    Off,
    Ecma,
    Pure,
    PureText,
}

impl Runtime {
    pub(crate) fn enabled(self) -> bool {
        self != Self::Off
    }

    fn option(flag: &OsString) -> Option<Self> {
        match flag.to_str()? {
            "--require-ecma" => Some(Self::Ecma),
            "--pure" => Some(Self::Pure),
            "--pure-text" => Some(Self::PureText),
            _ => None,
        }
    }
}

/// Independent small-step evaluation additionally requires JavaScript emission.
#[derive(Debug, Clone, Copy, PartialEq, Eq)]
pub(super) struct Request<'a> {
    pub target: Target<'a>,
    pub runtime: Runtime,
}

impl<'a> From<Target<'a>> for Request<'a> {
    fn from(target: Target<'a>) -> Self {
        Self {
            target,
            runtime: Runtime::Off,
        }
    }
}

impl<'a> Request<'a> {
    pub(super) fn parse(args: &'a [OsString]) -> Result<(bool, Self, &'a [OsString])> {
        let (project, rest) = match args {
            [first, rest @ ..] if first == "--project" => (true, rest),
            _ => (false, args),
        };
        let (runtime, rest) = match rest.split_first() {
            Some((flag, tail)) => Runtime::option(flag)
                .map(|runtime| (runtime, tail))
                .unwrap_or((Runtime::Off, rest)),
            None => (Runtime::Off, rest),
        };
        let (project, target, inputs) = if project {
            let (target, inputs) = Target::project(rest)?;
            (true, target, inputs)
        } else {
            Target::options(rest)?
        };
        let target = if runtime.enabled() && target == Target::Off {
            Target::Verify
        } else {
            target
        };
        Ok((project, Self { target, runtime }, inputs))
    }
}

impl<'a> Target<'a> {
    pub(super) fn parse(args: &'a [OsString]) -> Result<(Self, &'a [OsString])> {
        match args {
            [flag, tail @ ..] if flag == "--require-js" => Ok((Self::Verify, tail)),
            [flag, rest @ ..] if flag == "--emit-js" || flag == "--match-js" => {
                let [path, tail @ ..] = rest else {
                    return Err(super::USAGE.into());
                };
                let path = Path::new(path);
                if !matches!(
                    path.extension().and_then(|ext| ext.to_str()),
                    Some("js" | "mjs")
                ) {
                    return Err("expected a JavaScript module path ending in .js or .mjs".into());
                }
                let target = if flag == "--emit-js" {
                    Self::Save(path)
                } else {
                    Self::Match(path)
                };
                Ok((target, tail))
            }
            _ => Ok((Self::Off, args)),
        }
    }

    /// A project can publish an entire directory, whereas a single
    /// source can only publish its own module.
    pub(super) fn project(rest: &'a [OsString]) -> Result<(Self, &'a [OsString])> {
        let (target, tail) = match rest {
            [flag, dir, tail @ ..] if flag == "--emit-js-dir" || flag == "--match-js-dir" => {
                if dir.is_empty() {
                    return Err("expected a JavaScript directory path".into());
                }
                let path = Path::new(dir);
                let target = if flag == "--emit-js-dir" {
                    Self::Save(path)
                } else {
                    Self::Match(path)
                };
                (target, tail)
            }
            [flag, ..] if flag == "--emit-js-dir" || flag == "--match-js-dir" => {
                return Err("expected a JavaScript directory path".into());
            }
            [flag, ..] if flag == "--emit-js" || flag == "--match-js" => {
                return Err("use --emit-js-dir or --match-js-dir with --project".into());
            }
            other => Self::parse(other)?,
        };
        Ok((target, tail))
    }

    pub(super) fn options(args: &'a [OsString]) -> Result<(bool, Self, &'a [OsString])> {
        match args {
            [flag, rest @ ..] if flag == "--project" => {
                let (target, tail) = Self::project(rest)?;
                Ok((true, target, tail))
            }
            [js, flag, tail @ ..] if js == "--require-js" && flag == "--project" => {
                Ok((true, Self::Verify, tail))
            }
            [js, _, flag, tail @ ..]
                if (js == "--emit-js-dir" || js == "--match-js-dir") && flag == "--project" =>
            {
                let (target, _) = Self::project(&args[..2])?;
                Ok((true, target, tail))
            }
            [flag, ..] if flag == "--emit-js-dir" || flag == "--match-js-dir" => {
                Err("directory outputs require --project and a directory path".into())
            }
            _ => {
                let (target, tail) = Self::parse(args)?;
                if tail.first().is_some_and(|x| x == "--project") {
                    return Err("use --emit-js-dir or --match-js-dir with --project".into());
                }
                Ok((false, target, tail))
            }
        }
    }

    pub(super) fn capture(&self, work: &Path, source: &str) -> Result<Option<String>> {
        if *self == Self::Off {
            return Ok(None);
        }
        let js = emit(work, source)?;
        self.check(&js)?;
        Ok(Some(js))
    }

    pub(super) fn check(&self, js: &str) -> Result<()> {
        if let Self::Match(path) = self {
            if fs::read(path)? != js.as_bytes() {
                return Err("JavaScript differs from the freshly emitted module".into());
            }
        }
        Ok(())
    }

    pub(super) fn save(&self, js: &str) -> Result<()> {
        if let Self::Save(path) = self {
            let mut out = fs::File::create_new(path)?;
            out.write_all(js.as_bytes())?;
        }
        Ok(())
    }
}

pub(super) fn check_input(input: &Path, source: &str) -> Result<()> {
    if !input.symlink_metadata()?.is_file() || fs::read(input)? != source.as_bytes() {
        let name = input.file_name().unwrap_or_default().to_string_lossy();
        return Err(format!("JavaScript emission requires the exact {name} snapshot").into());
    }
    Ok(())
}

fn read_output(dir: &Path) -> Result<String> {
    let mut entries = fs::read_dir(dir)?;
    let file = entries
        .next()
        .transpose()?
        .ok_or("missing emitted input.js")?;
    if file.file_name() != "input.js"
        || !file.file_type()?.is_file()
        || entries.next().transpose()?.is_some()
    {
        return Err("expected exactly one regular output file named input.js".into());
    }
    let js = fs::read_to_string(file.path())?;
    if js.trim().is_empty() {
        return Err("empty emitted input.js".into());
    }
    Ok(js)
}

/// Compile the checked, closed module in its private workspace. Never reuse
/// an existing output directory, even when the same input is verified twice.
pub(super) fn emit(work: &Path, source: &str) -> Result<String> {
    // Reject imports, reference directives and diagnostic suppressions even
    // if the caller did not go through read_program.
    program::translate(source)?;
    emit_checked(work, source)
}

pub(super) fn emit_stateful(
    work: &Path,
    source: &str,
) -> Result<(String, program::stateful::Surface)> {
    let surface = program::stateful::inspect(source)?;
    Ok((emit_checked(work, source)?, surface))
}

pub(super) fn emit_heap(work: &Path, source: &str) -> Result<(String, &'static str)> {
    let name = program::stateful::inspect_heap(source)?;
    Ok((emit_checked(work, source)?, name))
}

pub(super) fn emit_checked(work: &Path, source: &str) -> Result<String> {
    emit_language(work, source, crate::Language::Ts, crate::ModuleTarget::Es)
}

/// Classic scripts may contain a with statement. Strict TypeScript and
/// modules reject it. Parse the captured .js bytes without transcription,
/// type assertions or executing the script. Lean independently decodes
/// the entire input, including its contract.
pub(super) fn parse_script(binary: &Path, input: &Path, source: &str) -> Result<()> {
    check_input(input, source)?;
    let dir = input.parent().ok_or("missing script directory")?;
    let types = tempfile::tempdir_in(dir)?;
    let output = Command::new(binary)
        .current_dir(dir)
        .env("TSRS_FAST", "0")
        .args([
            "--ignoreConfig",
            "--allowJs",
            "--checkJs",
            "false",
            "--noEmit",
            "--strict",
            "false",
            "--module",
            "esnext",
            "--moduleDetection",
            "legacy",
            "--target",
            "esnext",
            "--noResolve",
            "--pretty",
            "false",
            "--typeRoots",
        ])
        .arg(types.path())
        .arg(input.file_name().ok_or("missing script name")?)
        .output()?;
    if !output.status.success() || !output.stdout.is_empty() || !output.stderr.is_empty() {
        return Err(format!("invalid JavaScript script\n{}", output_text(output)?).into());
    }
    check_input(input, source)
}

pub(super) fn emit_language(
    work: &Path,
    source: &str,
    language: crate::Language,
    target: crate::ModuleTarget,
) -> Result<String> {
    let input = work.join(language.snapshot());
    if language == crate::Language::Js {
        parse_script(&compiler(), &input, source)?;
        return Ok(source.to_owned());
    }
    check_input(&input, source)?;
    let out = tempfile::tempdir_in(work)?;
    let types = tempfile::tempdir_in(work)?;
    let binary = compiler();
    let output = Command::new(&binary)
        .current_dir(work)
        .env("TSRS_FAST", "0")
        .args([
            "--ignoreConfig",
            "--strict",
            "--noEmitOnError",
            "--pretty",
            "false",
            "--locale",
            "en",
            "--target",
            "esnext",
            "--removeComments",
            "--noResolve",
            "--rootDir",
            ".",
            "--typeRoots",
        ])
        .arg(types.path().file_name().expect("temporary directory name"))
        .arg("--outDir")
        .arg(out.path())
        .args(target.flags())
        .args(target.sibling())
        .args(language.flags())
        .arg(language.snapshot())
        .output()
        .map_err(|e| format!("cannot run {}: {e}", binary.display()))?;
    if !output.status.success() || !output.stdout.is_empty() || !output.stderr.is_empty() {
        return Err(format!("JavaScript emission failed\n{}", output_text(output)?).into());
    }
    check_input(&input, source)?;
    let js = read_output(out.path())?;
    validate(out.path(), types.path(), target)?;
    if read_output(out.path())? != js {
        return Err("JavaScript output changed during validation".into());
    }
    Ok(js)
}

// The semantic reader assumes well-formed ECMAScript input. Reparse the
// exact bytes as JavaScript, including automatic semicolon insertion and
// reserved word checks. The emitted module is never loaded or run.
fn validate(dir: &Path, types: &Path, target: crate::ModuleTarget) -> Result<()> {
    let output = Command::new(compiler())
        .current_dir(dir)
        .env("TSRS_FAST", "0")
        .args([
            "--ignoreConfig",
            "--strict",
            "--noEmit",
            "--allowJs",
            "--checkJs",
            "false",
            "--pretty",
            "false",
            "--locale",
            "en",
            "--target",
            "esnext",
            "--noResolve",
            "--rootDir",
            ".",
            "--typeRoots",
        ])
        .arg(types)
        .args(target.flags())
        .arg("input.js")
        .output()?;
    if !output.status.success() || !output.stdout.is_empty() || !output.stderr.is_empty() {
        return Err(format!("invalid emitted JavaScript\n{}", output_text(output)?).into());
    }
    Ok(())
}

#[cfg(test)]
mod tests {
    use super::*;

    const SOURCE: &str = "// a private comment
        export function id(x: bigint): bigint { return x; }
        function id_ensures(x: bigint, r: bigint): boolean { return x === r; }";

    #[test]
    fn requires_exact_closed_source_before_compilation() -> Result<()> {
        let temp = tempfile::tempdir()?;
        let work = temp.path().canonicalize()?;
        let snapshot = work.join("input.ts");
        fs::write(&snapshot, SOURCE)?;
        let error = emit(&work, &format!("{SOURCE}\n")).unwrap_err().to_string();
        assert!(error.contains("exact input.ts"), "{error}");
        let referenced = format!(
            r#"/// <reference path="../other.ts" />
{SOURCE}"#
        );
        fs::write(snapshot, &referenced)?;
        let error = emit(&work, &referenced).unwrap_err().to_string();
        assert!(error.contains("external references"), "{error}");
        Ok(())
    }

    #[test]
    fn output_must_be_one_nonempty_utf8_module() -> Result<()> {
        let temp = tempfile::tempdir()?;
        let dir = temp.path();
        let js = dir.join("input.js");
        assert!(read_output(dir).is_err());
        fs::write(&js, " \n")?;
        assert!(read_output(dir).is_err());
        fs::write(&js, [0xff])?;
        assert!(read_output(dir).is_err());
        let bytes = "export const name = 'あ';\r\n";
        fs::write(&js, bytes)?;
        assert_eq!(read_output(dir)?, bytes);
        fs::write(dir.join("other.js"), bytes)?;
        assert!(read_output(dir).is_err());
        fs::remove_file(js)?;
        assert!(read_output(dir).is_err());
        Ok(())
    }

    #[test]
    #[cfg(unix)]
    fn output_cannot_link_to_another_file() -> Result<()> {
        let temp = tempfile::tempdir()?;
        let dir = temp.path().join("out");
        fs::create_dir(&dir)?;
        fs::write(temp.path().join("other.js"), "export {};")?;
        std::os::unix::fs::symlink("../other.js", dir.join("input.js"))?;
        assert!(read_output(&dir).is_err());
        Ok(())
    }

    #[test]
    #[ignore = "requires release tsc-rs CLI"]
    fn rejects_emission_diagnostics() -> Result<()> {
        let temp = tempfile::tempdir()?;
        let work = temp.path().canonicalize()?;
        // The parameter name is reserved in strict modules.
        let source = SOURCE
            .replace("id(x: bigint)", "id(implements: bigint)")
            .replace("return x;", "return implements;");
        fs::write(work.join("input.ts"), &source)?;
        let error = emit(&work, &source).unwrap_err().to_string();
        assert!(
            error.contains("JavaScript emission failed") && error.contains("TS1214"),
            "{error}"
        );
        Ok(())
    }

    #[test]
    #[ignore = "requires release tsc-rs CLI"]
    fn rejects_malformed_javascript_before_using_the_semantic_reader() -> Result<()> {
        let dir = tempfile::tempdir()?;
        let types = tempfile::tempdir()?;
        for body in [
            "const n = x return n;",
            "return x < = 0n;",
            r"ret\u0075rn x;",
        ] {
            fs::write(
                dir.path().join("input.js"),
                format!("export function f(x) {{ {body} }}"),
            )?;
            let error = validate(dir.path(), types.path(), crate::ModuleTarget::Es)
                .unwrap_err()
                .to_string();
            assert!(
                error.contains("invalid emitted JavaScript"),
                "{body}: {error}"
            );
        }
        Ok(())
    }

    #[test]
    #[ignore = "requires release tsc-rs CLI"]
    fn emits_fresh_esnext_module_from_the_snapshot() -> Result<()> {
        let temp = tempfile::tempdir()?;
        let work = temp.path().canonicalize()?;
        fs::write(work.join("input.ts"), SOURCE)?;
        fs::write(work.join("input.js"), "stale")?;
        let js = emit(&work, SOURCE)?;
        assert!(js.contains("export function id(x)"), "{js}");
        assert!(js.contains("return x === r;"), "{js}");
        assert!(!js.contains("bigint") && !js.contains("private comment"));
        assert_eq!(emit(&work, SOURCE)?, js);
        assert_eq!(fs::read_to_string(work.join("input.js"))?, "stale");
        Ok(())
    }
}
