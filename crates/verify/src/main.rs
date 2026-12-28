//! A whole-file verifier for closed TypeScript fragments.
#![forbid(unsafe_code)]
mod compare;
mod guard;
mod harness;
mod javascript;
mod program;
mod project;
mod proof;

use std::fs;
use std::io::Write;
use std::path::{Path, PathBuf};
use std::process::{Command, ExitCode, Output};
use std::sync::LazyLock;

type Result<T> = std::result::Result<T, Box<dyn std::error::Error>>;

static ROOT: LazyLock<PathBuf> = LazyLock::new(|| {
    Path::new(env!("CARGO_MANIFEST_DIR"))
        .join("../..")
        .canonicalize()
        .expect("workspace root")
});

fn output_text(output: Output) -> Result<String> {
    Ok(String::from_utf8(output.stdout)? + &String::from_utf8(output.stderr)?)
}

fn lean(work: &Path, file: &Path, flags: &[&str]) -> Result<String> {
    harness::lean_time::Kind::Proof.time(|| invoke_lean(work, file, flags))
}

fn lean_probe(work: &Path, file: &Path) -> Result<String> {
    harness::lean_time::Kind::Search.time(|| invoke_lean(work, file, &[]))
}

// Limit internal parallelism for both the search and kernel checks.
// The harness controls file-level parallelism separately with --jobs.
const LEAN_THREADS: &str = "1";

fn lean_command(work: &Path) -> Command {
    let mut command = Command::new("lean");
    command
        .current_dir(ROOT.join("proofs"))
        .env("LEAN_PATH", work)
        .env("LEAN_NUM_THREADS", LEAN_THREADS)
        .arg(format!("-j{LEAN_THREADS}"))
        .arg("-DwarningAsError=true");
    command
}

fn invoke_lean(work: &Path, file: &Path, flags: &[&str]) -> Result<String> {
    #[cfg(test)]
    if flags.is_empty() {
        if let Some(output) = proof::library::test_cache::run(work, file)? {
            return Ok(output);
        }
    }
    let output = lean_command(work).args(flags).arg(file).output()?;
    if !output.status.success() {
        return Err(format!(
            "Lean could not verify {}\n{}",
            file.display(),
            output_text(output)?
        )
        .into());
    }
    output_text(output)
}

fn compiler() -> PathBuf {
    ROOT.join("target/release/tsc-rs")
}

#[derive(Clone, Copy, Debug, PartialEq, Eq)]
enum Language {
    Ts,
    Tsx,
    Js,
}

impl Language {
    fn from_path(path: &Path) -> Result<Self> {
        match path.extension().and_then(|ext| ext.to_str()) {
            Some("ts") if !path.to_string_lossy().ends_with(".d.ts") => Ok(Self::Ts),
            Some("tsx") if !path.to_string_lossy().ends_with(".d.tsx") => Ok(Self::Tsx),
            Some("js") => Ok(Self::Js),
            _ => Err("expected a .ts or .tsx implementation or a .js script".into()),
        }
    }

    fn snapshot(self) -> &'static str {
        match self {
            Self::Ts => "input.ts",
            Self::Tsx => "input.tsx",
            Self::Js => "input.js",
        }
    }

    fn flags(self) -> &'static [&'static str] {
        match self {
            Self::Ts | Self::Js => &[],
            Self::Tsx => &[
                "--jsx",
                "react",
                "--jsxFactory",
                "h",
                "--jsxFragmentFactory",
                "Fragment",
            ],
        }
    }

    fn read(self, path: &Path) -> Result<String> {
        if Self::from_path(path).ok() != Some(self) {
            return Err(match self {
                Self::Ts => "expected a .ts implementation file",
                Self::Tsx => "expected a .tsx implementation file",
                Self::Js => "expected a .js script",
            }
            .into());
        }
        Ok(fs::read_to_string(path)?)
    }
}

#[derive(Clone, Copy, Debug, PartialEq, Eq)]
enum ModuleTarget {
    Es,
    NamespaceProject,
    ImportTypes,
    CommonJs,
    Script,
}

impl ModuleTarget {
    fn flags(self) -> [&'static str; 4] {
        let format = match self {
            Self::Es | Self::ImportTypes | Self::NamespaceProject => "esnext",
            Self::Script => return ["--module", "esnext", "--moduleDetection", "legacy"],
            Self::CommonJs => "commonjs",
        };
        ["--module", format, "--moduleDetection", "force"]
    }

    // Explicitly include the only permitted sibling under --noResolve.
    // These options apply to TS roots, never to the standalone JS check.
    fn sibling(self) -> &'static [&'static str] {
        match self {
            Self::ImportTypes => &["--moduleResolution", "bundler", "types.d.ts"],
            _ => &[],
        }
    }
}

fn tsc(binary: &Path, source: &Path) -> Result<Output> {
    tsc_for(binary, source, ModuleTarget::Es)
}

fn tsc_for(binary: &Path, source: &Path, target: ModuleTarget) -> Result<Output> {
    let mut command = Command::new(binary);
    let types;
    if matches!(target, ModuleTarget::Script | ModuleTarget::ImportTypes) {
        types = tempfile::tempdir_in(source.parent().unwrap())?;
        command
            .args(["--noResolve", "--typeRoots"])
            .arg(types.path());
    }
    command
        .current_dir(source.parent().unwrap())
        .env("TSRS_FAST", "0")
        .args([
            "--ignoreConfig",
            "--strict",
            "--noEmit",
            "--pretty",
            "false",
            "--locale",
            "en",
            // Match the standard library and language level of ESNext
            // emission, including the resource management intrinsics.
            "--target",
            "esnext",
        ])
        .args(target.flags())
        .args(target.sibling())
        .args(if source.extension().is_some_and(|x| x == "tsx") {
            Language::Tsx.flags()
        } else {
            &[]
        })
        .arg(source.file_name().unwrap())
        .output()
        .map_err(|e| format!("cannot run {}: {e}", binary.display()).into())
}

fn typecheck(binary: &Path, source: &Path) -> Result<()> {
    typecheck_for(binary, source, ModuleTarget::Es)
}

fn typecheck_for(binary: &Path, source: &Path, target: ModuleTarget) -> Result<()> {
    let out = tsc_for(binary, source, target)?;
    if !out.status.success() || !out.stdout.is_empty() || !out.stderr.is_empty() {
        return Err(format!("type check failed\n{}", output_text(out)?).into());
    }
    Ok(())
}

#[derive(Clone, Copy, PartialEq, Eq)]
enum Mode {
    Source,
    AllowTranslation,
    Unique,
    Total,
    Exact,
}

impl Mode {
    fn unique(self) -> bool {
        matches!(self, Self::Unique | Self::Exact)
    }

    fn total(self) -> bool {
        matches!(self, Self::Total | Self::Exact)
    }
}

fn read_ts(path: &Path) -> Result<String> {
    Language::Ts.read(path)
}

fn read_program(path: &Path, work: &Path, filename: &str) -> Result<(String, program::Program)> {
    let source = read_ts(path)?;
    let program = program::translate(&source).map_err(|e| format!("{}: {e}", path.display()))?;
    let snapshot = work.join(filename);
    fs::write(&snapshot, &source)?;
    typecheck(&compiler(), &snapshot).map_err(|e| format!("{}: {e}", path.display()))?;
    Ok((source, program))
}

fn verify_module<'a>(
    path: &Path,
    emit: Option<&Path>,
    replay: Option<&Path>,
    mode: Mode,
    request: impl Into<javascript::Request<'a>>,
) -> Result<ExitCode> {
    let javascript::Request { target, runtime } = request.into();
    if target != javascript::Target::Off && mode == Mode::AllowTranslation {
        return Err("JavaScript verification requires direct source verification".into());
    }
    if let javascript::Target::Save(output) = target {
        if output.try_exists()? || Some(output) == emit {
            return Err(format!("expected a new JavaScript file: {}", output.display()).into());
        }
    }
    let temp = tempfile::tempdir()?;
    let work = temp.path().canonicalize()?;
    let (source, program) = read_program(path, &work, "input.ts")?;
    let js = target.capture(&work, &source)?;
    let report = match js.as_deref() {
        Some(module) => proof::verify_emission(&work, &program, &source, mode, module, runtime),
        None => proof::verify(&work, &program, &source, mode),
    }
    .map_err(|e| format!("{}: {e}", path.display()))?;
    let correct = report.failures == 0;
    let verdict = finish(
        path,
        emit,
        replay,
        mode != Mode::AllowTranslation,
        &program,
        report,
    )?;
    if let Some(js) = js {
        if verdict == ExitCode::SUCCESS {
            target.save(&js)?;
        }
        println!("JavaScript correspondence proved for the emitted ESNext module");
        if correct {
            println!("Source.JavaScript.TypedProgram proved");
        } else {
            println!("Source.JavaScript.ProgramCorrect refuted");
        }
    }
    if runtime.enabled() {
        runtime_verdict(correct, runtime);
    }
    Ok(verdict)
}

fn runtime_verdict(correct: bool, runtime: javascript::Runtime) {
    if runtime == javascript::Runtime::Pure {
        println!("Pure JavaScript proved for all procedures, with no host access or state change");
    } else if runtime == javascript::Runtime::PureText {
        println!("Pure JavaScript proved on typed inputs, with primitive string receivers and in-bounds integer indices at every text read");
    }
    if correct {
        println!("ECMA.Matches proved for every emitted JavaScript declaration");
        println!("ECMA.TypedProgram proved under the small-step rules");
    } else {
        println!("ECMA.TypedProgram refuted under the small-step rules");
    }
}

fn check_project_output(
    dir: &Path,
    modules: &[project::output::Output],
    emit: Option<&Path>,
) -> Result<()> {
    project::artifacts::check(dir, modules)?;
    if let Some(cert) = emit {
        let parent = cert
            .parent()
            .filter(|p| !p.as_os_str().is_empty())
            .unwrap_or(Path::new("."));
        if parent.canonicalize()? == dir.canonicalize()? {
            return Err("write the certificate outside the matched JavaScript directory".into());
        }
    }

    Ok(())
}

fn verify_project<'a>(
    entry: &Path,
    request: impl Into<javascript::Request<'a>>,
    emit: Option<&Path>,
    replay: Option<&Path>,
    mode: Mode,
) -> Result<ExitCode> {
    let javascript::Request { target, runtime } = request.into();
    if mode == Mode::AllowTranslation {
        return Err("projects require direct source interpretation".into());
    }
    let temp = tempfile::tempdir()?;
    let work = temp.path().canonicalize()?;
    if let javascript::Target::Save(dir) = target {
        if dir.try_exists()? || Some(dir) == emit {
            return Err(format!("expected a new JavaScript directory: {}", dir.display()).into());
        }
    }
    let with_js = target != javascript::Target::Off;
    let input = project::Project::load(entry)?;
    let program = input.translate()?;
    input.check(&work)?;
    let outputs = with_js
        .then(|| project::output::emit(&input, &work))
        .transpose()?;
    if let (javascript::Target::Match(dir), Some(modules)) = (target, &outputs) {
        check_project_output(dir, modules, emit)?;
    }
    let report = proof::verify_project(&work, &program, &input, mode, outputs.as_deref(), runtime)?;
    let correct = report.failures == 0;
    let status = finish(entry, emit, replay, true, &program, report)?;
    if status == ExitCode::SUCCESS {
        if let (javascript::Target::Save(dir), Some(modules)) = (target, &outputs) {
            project::artifacts::save(dir, modules)?;
        }
    }
    println!(
        "Project modules: {} reachable from {}.ts",
        input.modules.len(),
        input.entry
    );
    if correct {
        println!("Source.Project.TypedProgram proved");
        if with_js {
            println!("Source.Project.EmittedTyped proved for all emitted ESNext modules");
        }
    } else {
        println!("Source.Project.ProgramCorrect refuted");
        if with_js {
            println!("Source.Project.EmittedCorrect refuted");
        }
    }
    if runtime.enabled() {
        runtime_verdict(correct, runtime);
    }
    Ok(status)
}

fn finish(
    path: &Path,
    emit: Option<&Path>,
    replay: Option<&Path>,
    require_source: bool,
    program: &program::Program,
    report: proof::Report,
) -> Result<ExitCode> {
    if require_source && !report.translated.is_empty() {
        return Err(format!(
            "{}: independent source interpretation unavailable for {}",
            path.display(),
            report.translated.join(", ")
        )
        .into());
    }
    certificate(&report.certificate, emit, replay)?;
    Ok(verdict(program, report))
}

fn certificate(code: &str, emit: Option<&Path>, replay: Option<&Path>) -> Result<()> {
    if let Some(cert) = replay {
        if fs::read(cert)? != code.as_bytes() {
            return Err("certificate differs from the freshly verified file".into());
        }
    }
    if let Some(cert) = emit {
        let mut f = fs::File::create_new(cert)?;
        f.write_all(code.as_bytes())?;
    }
    Ok(())
}

fn compare_modules(
    relation: proof::Relation,
    project: bool,
    with_js: bool,
    old: &Path,
    new: &Path,
    emit: Option<&Path>,
    replay: Option<&Path>,
) -> Result<ExitCode> {
    let temp = tempfile::tempdir()?;
    let work = temp.path().canonicalize()?;
    let (first, second, report) = if project {
        project::compare::verify(&work, old, new, relation, with_js, proof::Model::Standalone)?
    } else {
        let (x, first) = read_program(old, &work, "original.ts")?;
        let (y, second) = read_program(new, &work, "replacement.ts")?;
        let report = proof::compare_files(&work, (&first, &x), (&second, &y), relation, with_js)
            .map_err(|e| format!("{} and {}: {e}", old.display(), new.display()))?;
        (first.claims.len(), second.claims.len(), report)
    };
    certificate(&report.certificate, emit, replay)?;
    let kind = if project { "Project." } else { "" };
    let inputs = if project { "projects" } else { "files" };
    println!("Source.{kind}TypedProgram proved in both {inputs} ({first} and {second} contracts)");
    if with_js {
        println!("JavaScript correspondence proved for both sets of emitted ESNext modules");
    }
    for change in &report.export_changes {
        println!("{change}");
    }
    if !report.export_changes.is_empty() && report.difference.is_none() {
        println!("The source comparison succeeded, but the public interface changed");
        return Ok(ExitCode::FAILURE);
    }
    if (project || with_js) && report.difference.is_none() {
        let goal = match relation {
            proof::Relation::Equivalent => "PublicEquivalent",
            proof::Relation::Refinement => "PublicRefines",
        };
        if project {
            println!("Source.Project.Versions.{goal} proved");
            if with_js {
                println!("Source.Project.Versions.Emitted{goal} proved");
            }
        } else {
            println!("Source.JavaScript.Versions.{goal} proved");
        }
    }
    if let Some(reason) = report.difference {
        let name = match relation {
            proof::Relation::Equivalent => "Source.Equivalent",
            proof::Relation::Refinement => "Source.Refines",
        };
        println!("{name} refuted\n{reason}");
        for function in &report.unknown {
            println!("{function}: comparison unknown");
        }
        Ok(ExitCode::FAILURE)
    } else {
        if relation == proof::Relation::Refinement {
            println!(
                "Source.Refines proved (original contracts preserved = {})",
                first
            );
            println!("Original client proofs preserved for every trace allowed by the new specifications");
            return Ok(ExitCode::SUCCESS);
        }
        println!("Source.Equivalent proved (matching contracts = {})", first);
        println!("Source.Preserves proved for every typed call chain");
        println!("Source.Equivalent.client proved for every typed client");
        Ok(ExitCode::SUCCESS)
    }
}

fn verdict(program: &program::Program, report: proof::Report) -> ExitCode {
    println!(
        "Source-level contracts: {}/{}",
        program.claims.len() - report.translated.len(),
        program.claims.len()
    );
    if report.translated.is_empty() {
        println!(
            "Source.ProgramCorrect {}",
            if report.failures == 0 {
                "proved"
            } else {
                "refuted"
            }
        );
        if report.failures == 0 {
            println!("Source.TypedProgram proved");
        }
    } else {
        println!(
            "Contracts using the Rust translation: {}",
            report.translated.join(", ")
        );
    }
    if report.failures > 0 {
        let proved = program.claims.len() - report.failures - report.unknown;
        println!(
            "Contracts: {proved} proved, {} refuted, {} unknown",
            report.failures, report.unknown
        );
    }
    for message in report.messages {
        println!("{message}");
    }
    if report.failures == 0 {
        match program.claims.len() {
            1 => println!("FileCorrect proved for 1 function"),
            n => println!("FileCorrect proved for all {n} functions"),
        }
        let mut code = ExitCode::SUCCESS;
        for (goal, summary, ok, bad) in [
            (
                "Source.UniquelySpecified",
                report.uniqueness,
                "unique",
                "ambiguous",
            ),
            (
                "Source.TotalSpecifications",
                report.totality,
                "total",
                "faults",
            ),
        ] {
            let Some(proof::Summary { refuted, unknown }) = summary else {
                continue;
            };
            if refuted == 0 && unknown == 0 {
                println!("{goal} proved");
            } else {
                let proved = program.claims.len() - refuted - unknown;
                let status = if refuted > 0 { "refuted" } else { "unknown" };
                println!("{goal} {status} ({proved} {ok}, {refuted} {bad}, {unknown} unknown)");
                if refuted > 0 {
                    code = ExitCode::FAILURE;
                } else if code == ExitCode::SUCCESS {
                    code = ExitCode::from(2);
                }
            }
        }
        code
    } else {
        println!(
            "FileCorrect refuted by {} counterexample(s)",
            report.failures
        );
        ExitCode::FAILURE
    }
}

fn operation_result(scope: &str, report: &proof::effects::Report) -> ExitCode {
    if report.failures == 0 {
        if scope == proof::operations::Feature::With.scope() {
            println!("{scope}.ProgramCorrect proved for the JavaScript script");
        } else {
            println!("{scope}.ProgramCorrect proved for this source and emission");
        }
    } else {
        println!("{scope}.Corresponds proved");
    }
    for line in &report.messages {
        println!("{line}");
    }
    if report.failures == 0 {
        ExitCode::SUCCESS
    } else {
        println!(
            "{scope}.ProgramCorrect refuted by {} counterexample(s)",
            report.failures
        );
        ExitCode::FAILURE
    }
}

#[derive(Clone, Copy)]
enum Execution {
    State,
    Heap,
    Operation(proof::operations::Feature),
    TypeLevel,
}

fn generic_domains() {
    println!("Type arguments range over all value sets within the modeled bounds.");
    println!("The object bound admits only object and function references. TypeScript can also accept primitives via wrapper types.");
}

fn verify_execution(args: &[std::ffi::OsString], execution: Execution) -> Result<ExitCode> {
    let contract_project = match execution {
        Execution::Operation(f) if f.contract_project() => Some(f),
        _ => None,
    };
    let (target, rest) = if contract_project.is_some() {
        javascript::Target::project(args)?
    } else {
        javascript::Target::parse(args)?
    };
    if matches!(
        execution,
        Execution::Operation(proof::operations::Feature::With)
    ) && target != javascript::Target::Off
    {
        return Err(
            "a classic JavaScript script is checked directly and has no compiler output".into(),
        );
    }
    let type_level = matches!(execution, Execution::TypeLevel)
        || matches!(execution, Execution::Operation(f) if f.type_only());
    if type_level && target != javascript::Target::Off {
        return Err("a type-level check has no JavaScript output".into());
    }
    let (path, rest) = rest.split_first().ok_or(USAGE)?;
    let path = Path::new(path);
    let (declaration, options) = match execution {
        Execution::Operation(feature) if feature.needs_declaration() => {
            let (decl, options) = rest.split_first().ok_or(USAGE)?;
            let declaration = proof::operations::Declaration::read(feature, path, Path::new(decl))?;
            (Some(declaration), options)
        }
        _ => (None, rest),
    };
    let (emit, replay) = match options {
        [] => (None, None),
        [flag, file] if flag == "--emit" => (Some(Path::new(file)), None),
        [flag, file] if flag == "--replay" => (None, Some(Path::new(file))),
        _ => return Err(USAGE.into()),
    };
    if let javascript::Target::Save(dest) = target {
        if dest.try_exists()? || Some(dest) == emit {
            let kind = if contract_project.is_some() {
                "directory"
            } else {
                "file"
            };
            return Err(format!("expected a new JavaScript {kind}: {}", dest.display()).into());
        }
    }
    if let Some(feature) = contract_project {
        let temp = tempfile::tempdir()?;
        let work = temp.path().canonicalize()?;
        let input = project::ContractProject::load(path, feature)?;
        let outputs = input.emit(&work)?;
        if let javascript::Target::Match(dir) = target {
            check_project_output(dir, &outputs, emit)?;
        }
        let report = proof::operations::verify_contract_project(
            &work,
            &input,
            &outputs,
            proof::Model::Standalone,
        )?;
        certificate(&report.certificate, emit, replay)?;
        if let javascript::Target::Save(dir) = target {
            if report.failures == 0 {
                project::artifacts::save(dir, &outputs)?;
            }
        }
        let kind = if feature == proof::operations::Feature::CommonJsProject {
            "CommonJS"
        } else {
            "ES namespace"
        };
        println!(
            "{kind} project: {} reachable module(s)",
            input.modules.len()
        );
        return Ok(operation_result(feature.scope(), &report));
    }
    let language = match &execution {
        Execution::Operation(feature) => feature.language(),
        _ => Language::Ts,
    };
    let source = language.read(path)?;
    let temp = tempfile::tempdir()?;
    let work = temp.path().canonicalize()?;
    fs::write(work.join(language.snapshot()), &source)?;
    let format = proof::Model::Standalone;
    if type_level {
        let (feature, names) = if let Execution::Operation(f) = execution {
            f.resolve(&source)?
        } else {
            proof::operations::Feature::type_contract(&source)?
        };
        let rejected = feature.check_types(&compiler(), &work, &source)?;
        let report = feature
            .verify_types(&work, &source, &names, &rejected, format)
            .map_err(|err| format!("{}: {err}", path.display()))?;
        certificate(&report.certificate, emit, replay)?;
        println!("TypeScript source only, {} claim(s)", names.len());
        if feature.generic_type() {
            generic_domains();
        }
        for (i, message) in report.messages.iter().enumerate() {
            if let Some(counts) = &report.type_instances {
                println!("{message} ({} type instantiation(s) checked)", counts[i]);
            } else {
                println!("{message}");
            }
        }
        let goal = if feature.source_function() {
            "TypeCorrect"
        } else {
            "ProgramCorrect"
        };
        return if report.failures == 0 {
            println!("{}.{goal} proved", feature.scope());
            Ok(ExitCode::SUCCESS)
        } else {
            println!(
                "{}.{goal} refuted by {} counterexample(s)",
                feature.scope(),
                report.failures
            );
            Ok(ExitCode::FAILURE)
        };
    }
    let (js, report, scope, note) = if let Execution::Operation(feature) = execution {
        let (feature, name, js) = feature.emit(&work, &source, declaration.as_ref())?;
        target.check(&js)?;
        let texts = proof::operations::Texts {
            source: &source,
            js: &js,
            declaration: declaration.as_ref(),
        };
        let report = feature.verify(&work, texts, name, format);
        (js, report, feature.scope(), feature.note().to_owned())
    } else if matches!(execution, Execution::Heap) {
        let (js, name) = javascript::emit_heap(&work, &source)?;
        target.check(&js)?;
        let report = proof::effects::heap::verify(&work, &source, &js, name, format);
        (
            js,
            report,
            "ECMA.Effect.Heap",
            "writable own bigint balance fields, including aliases".to_owned(),
        )
    } else {
        let (js, surface) = javascript::emit_stateful(&work, &source)?;
        target.check(&js)?;
        let report = proof::effects::verify(&work, &source, &js, &surface, format);
        let note = format!(
            "{} mutable bindings, {} declarations",
            surface.cells.len(),
            surface.functions.len()
        );
        (js, report, "ECMA.Effect", note)
    };
    let report = report.map_err(|e| format!("{}: {e}", path.display()))?;
    certificate(&report.certificate, emit, replay)?;
    if report.failures == 0 {
        target.save(&js)?;
    }
    if let Execution::Operation(feature) = execution {
        if feature.generic() {
            generic_domains();
        }
        return Ok(operation_result(scope, &report));
    }
    println!("{scope}.Corresponds proved ({note})");
    for line in &report.messages {
        println!("{line}");
    }
    if report.failures == 0 {
        match report.messages.len() {
            1 => println!("{scope}.ProgramCorrect proved for 1 function"),
            n => println!("{scope}.ProgramCorrect proved for all {n} functions"),
        }
        Ok(ExitCode::SUCCESS)
    } else {
        println!(
            "{scope}.ProgramCorrect refuted by {} counterexample(s)",
            report.failures
        );
        Ok(ExitCode::FAILURE)
    }
}

const USAGE: &str = "Usage: ts-verify [--require-ecma | --pure | --pure-text] [--require-js | --emit-js NEW.js | --match-js FILE.js] [--require-source | --allow-translation | [--require-unique] [--require-total-spec]] FILE.ts [--emit NEW.lean | --replay FILE.lean]\n       ts-verify --project [--require-ecma | --pure | --pure-text] [--require-js | --emit-js-dir NEW_DIR | --match-js-dir DIR] [--require-unique] [--require-total-spec] ENTRY.ts [--emit NEW.lean | --replay FILE.lean]\n       ts-verify [--project] [--require-js] (--equivalent | --refines) BEFORE.ts AFTER.ts [--emit NEW.lean | --replay FILE.lean]\n       ts-verify (--stateful | --heap | --async | --async-spec | --resources | --async-chain | --generator | --yields | --returns | --delegate | --async-generator | --async-yields | --async-returns | --async-queue | --for-await | --async-iteration | --async-array-fold | --async-array-find | --async-using | --disposable-stack | --consume | --for-of | --regexp | --regexp-index | --regexp-position | --array-read | --array-methods | --array-search | --array-indexed | --array-sort | --array-stack | --array-splice | --array-range | --array-sparse | --array-foreach | --for-in | --object-assign | --object-script | --object-graph | --fluent | --enum | --namespace | --commonjs | --generic | --generic-pair | --generic-module | --generic-call | --overload | --asserts | --assign-spec | --define | --delete | --collections | --collection-spec | --class | --class-spec | --static-spec | --local | --constructor | --computed | --factory | --receiver | --setter | --visibility | --decorators | --construct | --blocks | --closure | --proxy | --proxy-spec | --prototype | --prototype-spec | --promise | --thenable | --deferred | --adoption | --combinator | --destructure | --loop) [--emit-js NEW.js | --match-js FILE.js] FILE.ts [--emit NEW.lean | --replay FILE.lean]\n       ts-verify (--commonjs --project | --commonjs-project | --namespace --project | --namespace-project) [--emit-js-dir NEW_DIR | --match-js-dir DIR] ENTRY.ts [--emit NEW.lean | --replay FILE.lean]\n       ts-verify --js-with FILE.js [--emit NEW.lean | --replay FILE.lean]\n       ts-verify --umd [--emit-js NEW.js | --match-js FILE.js] IMPLEMENTATION.ts API.d.ts [--emit NEW.lean | --replay FILE.lean]\n       ts-verify --import-types [--emit-js NEW.js | --match-js FILE.js] IMPLEMENTATION.ts types.d.ts [--emit NEW.lean | --replay FILE.lean]\n       ts-verify (--jsx | --jsx-contracts) [--emit-js NEW.js | --match-js FILE.js] FILE.tsx [--emit NEW.lean | --replay FILE.lean]\n       ts-verify --proof-only | --check [--jobs N]\n       ts-verify (--type-level | --generic-type | --generic-pair-type | --generic-module-type | --generic-call-type | --overload-type | --type-guards | --asserts-type | --variance) FILE.ts [--emit NEW.lean | --replay FILE.lean]\n       ts-verify --batch [--json] [--jobs N] [--type-level] [--project [--commonjs | --namespace]] [--require-ecma | --pure | --pure-text] [--require-unique] [--require-total-spec] FILE...\n       ts-verify --harness [--pure | --pure-text | --type-level] [--syntax | --types | --node [--strict]] [--case NAME]... [--repeat N] [--jobs N] [--json] [--baseline REPORT.json]";
fn run() -> Result<ExitCode> {
    let args: Vec<_> = std::env::args_os().skip(1).collect();
    if let [flag, input @ ..] = args.as_slice() {
        if flag == "--batch" {
            return harness::batch::run(input);
        }
        if flag == "--harness" {
            return harness::run(input);
        }
        if let [next, tail @ ..] = input {
            let system = match (flag.to_str(), next.to_str()) {
                (Some("--project"), Some(system)) | (Some(system), Some("--project")) => {
                    proof::operations::Feature::project_flag(system)
                }
                _ => None,
            };
            if let Some(feature) = system {
                return verify_execution(tail, Execution::Operation(feature));
            }
        }
        let execution = match flag.to_str() {
            Some("--type-level") => Some(Execution::TypeLevel),
            Some("--stateful") => Some(Execution::State),
            Some("--heap") => Some(Execution::Heap),
            Some(other) => proof::operations::Feature::from_flag(other).map(Execution::Operation),
            None => None,
        };
        if let Some(mode) = execution {
            return verify_execution(input, mode);
        }
    }
    let (project, request, inputs) = javascript::Request::parse(&args)?;
    if let [flag, rest @ ..] = inputs {
        if flag == "--equivalent" || flag == "--refines" {
            let relation = if flag == "--equivalent" {
                proof::Relation::Equivalent
            } else {
                proof::Relation::Refinement
            };
            let [before, after, options @ ..] = rest else {
                return Err(USAGE.into());
            };
            let (emit, replay) = match options {
                [] => (None, None),
                [key, file] if key == "--emit" => (Some(Path::new(file)), None),
                [key, file] if key == "--replay" => (None, Some(Path::new(file))),
                _ => return Err(USAGE.into()),
            };
            if request.runtime.enabled() {
                return Err(
                    "--require-ecma, --pure and --pure-text verify one program at a time".into(),
                );
            }
            let with_js = match request.target {
                javascript::Target::Verify => true,
                javascript::Target::Off => false,
                _ => return Err(USAGE.into()),
            };
            return compare_modules(
                relation,
                project,
                with_js,
                Path::new(before),
                Path::new(after),
                emit,
                replay,
            );
        }
    }
    // A source-level proof is the default for builds. Falling back to a
    // translated term requires an explicit choice, including on replay.
    let (files, mode) = match inputs {
        [first, rest @ ..] if first == "--allow-translation" => (rest, Mode::AllowTranslation),
        [first, rest @ ..] if first == "--require-source" => (rest, Mode::Source),
        [a, b, rest @ ..]
            if (a == "--require-unique" && b == "--require-total-spec")
                || (a == "--require-total-spec" && b == "--require-unique") =>
        {
            (rest, Mode::Exact)
        }
        [first, rest @ ..] if first == "--require-unique" => (rest, Mode::Unique),
        [first, rest @ ..] if first == "--require-total-spec" => (rest, Mode::Total),
        rest => (rest, Mode::Source),
    };
    let verify = |path: &Path, emit: Option<&Path>, replay: Option<&Path>| {
        if project {
            verify_project(path, request, emit, replay, mode)
        } else {
            verify_module(path, emit, replay, mode, request)
        }
    };
    match files {
        [flag] if flag == "--proof-only" && args.len() == 1 => compare::run(false, 1),
        [flag] if flag == "--check" && args.len() == 1 => compare::run(true, 1),
        [flag, option, jobs] if flag == "--check" && option == "--jobs" && args.len() == 3 => {
            compare::run(true, harness::worker_count(jobs)?)
        }
        [flag] if flag == "--help" || flag == "-h" => {
            println!("{USAGE}");
            Ok(ExitCode::SUCCESS)
        }
        [file] => verify(Path::new(file), None, None),
        [file, flag, dest] if flag == "--emit" => {
            verify(Path::new(file), Some(Path::new(dest)), None)
        }
        [file, flag, cert] if flag == "--replay" => {
            verify(Path::new(file), None, Some(Path::new(cert)))
        }
        _ => Err(USAGE.into()),
    }
}

fn main() -> ExitCode {
    match run() {
        Ok(code) => code,
        Err(e) => {
            eprintln!("Not verified: {e}");
            ExitCode::from(2)
        }
    }
}

#[cfg(test)]
mod tests;
