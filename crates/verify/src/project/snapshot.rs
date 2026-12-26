//! Take a dependency-first snapshot of a closed directory of source files.
//! ES and CommonJS use the same isolation, inventory and byte checks.
use super::{output::Output, valid_name};
use crate::{compiler, output_text, ModuleTarget, Result};
use std::{collections::BTreeSet, ffi::OsString, fs, io::Write, path::Path, process::Command};

pub(super) fn load<M>(
    path: &Path,
    parse: impl Fn(String, String) -> Result<(M, Vec<String>)>,
) -> Result<(String, Vec<M>)> {
    let entry = path
        .file_name()
        .and_then(|s| s.to_str())
        .and_then(|s| s.strip_suffix(".ts"))
        .filter(|s| valid_name(s))
        .ok_or("expected a module named NAME.ts")?
        .to_owned();
    let dir = path.parent().ok_or("missing module directory")?;
    let mut modules = Vec::new();
    let mut completed = BTreeSet::new();
    let mut pending = BTreeSet::new();
    let mut stack = vec![(entry.clone(), None)];
    while let Some((name, module)) = stack.pop() {
        if let Some(unit) = module {
            pending.remove(&name);
            completed.insert(name);
            modules.push(unit);
        } else if !completed.contains(&name) {
            if !pending.insert(name.clone()) {
                return Err(format!("cyclic import at {name}.ts").into());
            }
            let filename = format!("{name}.ts");
            let path = dir.join(&filename);
            if !path
                .symlink_metadata()
                .map_err(|e| format!("{filename}: {e}"))?
                .is_file()
            {
                return Err(format!("{filename}: expected a regular TypeScript file").into());
            }
            let (unit, dependencies) = parse(name.clone(), fs::read_to_string(path)?)
                .map_err(|e| format!("{filename}: {e}"))?;
            let deps = dependencies.into_iter().rev().map(|key| (key, None));
            stack.push((name, Some(unit)));
            stack.extend(deps);
        }
    }

    Ok((entry, modules))
}

pub(super) struct Snapshot<'a> {
    pub format: ModuleTarget,
    pub modules: Vec<(&'a str, &'a str)>,
}

impl Snapshot<'_> {
    // Read the directory itself to catch case-only changes on a case-insensitive
    // filesystem, and reject links and subdirectories before reading any bytes.
    pub(super) fn inventory(&self, dir: &Path, ext: &str) -> Result<()> {
        let mut expected: BTreeSet<OsString> = self
            .modules
            .iter()
            .map(|(name, _)| format!("{name}.{ext}").into())
            .collect();
        if expected.len() != self.modules.len() || !dir.symlink_metadata()?.is_dir() {
            return Err("expected unique module files in a regular directory".into());
        }
        for entry in fs::read_dir(dir)? {
            let entry = entry?;
            if !entry.file_type()?.is_file() || !expected.remove(&entry.file_name()) {
                return Err(format!("unexpected module file {:?}", entry.file_name()).into());
            }
        }
        if !expected.is_empty() {
            return Err(format!("missing module files: {expected:?}").into());
        }
        Ok(())
    }

    fn stage(&self, work: &Path) -> Result<tempfile::TempDir> {
        let dir = tempfile::tempdir_in(work)?;
        for &(name, text) in &self.modules {
            fs::File::create_new(dir.path().join(format!("{name}.ts")))?
                .write_all(text.as_bytes())?;
        }
        Ok(dir)
    }

    fn command_with(&self, binary: &Path, dir: &Path, types: &Path, ext: &str) -> Command {
        let mut cmd = Command::new(binary);
        cmd.current_dir(dir)
            .env("TSRS_FAST", "0")
            .args([
                "--ignoreConfig",
                "--strict",
                "--pretty",
                "false",
                "--locale",
                "en",
                "--target",
                "esnext",
                "--rootDir",
                ".",
                "--typeRoots",
            ])
            .arg(types)
            .args(self.format.flags())
            .args(self.modules.iter().map(|(name, _)| format!("{name}.{ext}")));
        if matches!(
            self.format,
            ModuleTarget::Es | ModuleTarget::NamespaceProject
        ) {
            cmd.args(["--moduleResolution", "bundler"]);
        }
        if self.format != ModuleTarget::Es {
            cmd.arg("--noResolve");
        }
        cmd
    }

    pub(super) fn check_with(&self, work: &Path, binary: &Path) -> Result<()> {
        let dir = self.stage(work)?;
        let types = tempfile::tempdir_in(work)?;
        let output = self
            .command_with(binary, dir.path(), types.path(), "ts")
            .arg("--noEmit")
            .output()?;
        if !output.status.success() || !output.stdout.is_empty() || !output.stderr.is_empty() {
            return Err(format!("project type check failed\n{}", output_text(output)?).into());
        }

        Ok(())
    }

    pub(super) fn collect(&self, dir: &Path) -> Result<Vec<Output>> {
        self.inventory(dir, "js")?;
        self.modules
            .iter()
            .map(|&(name, _)| {
                let text = fs::read_to_string(dir.join(format!("{name}.js")))?;
                if text.trim().is_empty() {
                    return Err(format!("empty JavaScript for {name}.ts").into());
                }
                Ok(Output {
                    name: name.to_owned(),
                    text,
                    offset: 0,
                })
            })
            .collect()
    }

    pub(super) fn emit(&self, work: &Path) -> Result<Vec<Output>> {
        let src = self.stage(work)?;
        let types = tempfile::tempdir_in(work)?;
        let out = tempfile::tempdir_in(work)?;
        let mut command = self.command_with(&compiler(), src.path(), types.path(), "ts");
        if matches!(
            self.format,
            ModuleTarget::Es | ModuleTarget::NamespaceProject
        ) {
            command.arg("--verbatimModuleSyntax");
        }
        let emitted = command
            .args(["--noEmitOnError", "--removeComments", "--outDir"])
            .arg(out.path())
            .output()?;
        if !emitted.status.success() || !emitted.stdout.is_empty() || !emitted.stderr.is_empty() {
            return Err(format!(
                "project JavaScript emission failed\n{}",
                output_text(emitted)?
            )
            .into());
        }
        self.inventory(src.path(), "ts")?;
        for &(name, text) in &self.modules {
            if fs::read(src.path().join(format!("{name}.ts")))? != text.as_bytes() {
                return Err(format!("{name}.ts changed during emission").into());
            }
        }
        let modules = self.collect(out.path())?;
        let mut validation = self.command_with(&compiler(), out.path(), types.path(), "js");
        if self.format == ModuleTarget::Es {
            validation.arg("--noResolve");
        }
        let checked = validation
            .args(["--allowJs", "--checkJs", "false", "--noEmit"])
            .output()?;
        if !checked.status.success() || !checked.stdout.is_empty() || !checked.stderr.is_empty() {
            return Err(format!("invalid project JavaScript\n{}", output_text(checked)?).into());
        }
        self.inventory(out.path(), "js")?;
        for m in &modules {
            if fs::read(out.path().join(format!("{}.js", m.name)))? != m.text.as_bytes() {
                return Err(format!("{}.js changed during validation", m.name).into());
            }
        }
        Ok(modules)
    }
}
