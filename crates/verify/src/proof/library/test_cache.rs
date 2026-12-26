//! A test binary can check many independent full-size standalone files.
//! Cache only a byte-identical library prefix. Every generated suffix,
//! search, proof and audit is still run by Lean for the individual test.
use super::{probe_models, Batch, Result, MODELS};
use std::fs::{self, File};
use std::io::{self, Seek};
use std::path::Path;
use std::sync::Mutex;

const IMPORT: &str = "TestDependencies";

// Anonymous files keep the images off the test runner's heap. Closing the
// process also releases the cache without relying on a static destructor.
struct Prepared {
    prefix: String,
    images: Vec<(String, File)>,
}

static SEARCH: Mutex<Option<Prepared>> = Mutex::new(None);
static PROOF: Mutex<Option<Prepared>> = Mutex::new(None);

fn candidate(source: &str, prefix: &str) -> Option<String> {
    let suffix = source.strip_prefix(prefix)?;
    if !suffix.starts_with("\nopen Primitive\n") {
        return None;
    }
    // Classification and obligation diagnostics use original line numbers.
    let padding = "\n".repeat(prefix.lines().count());
    Some(format!("import {IMPORT}{padding}{suffix}"))
}

// Reconstruct exactly the bytes that the staged modules will cover. The
// only difference may be the import of each preceding compilation unit.
fn plan(search: bool) -> Result<(Batch, String)> {
    let mut batch = Batch::new();
    if search {
        batch.extend(IMPORT, &probe_models(false)?)?;
    } else {
        batch.extend(IMPORT, MODELS)?;
    }
    let mut prefix = String::from("import Std\n");
    let mut parent = "Std";
    for (name, code) in &batch.units {
        let body = code
            .strip_prefix(&format!("import {parent}\n"))
            .ok_or("unexpected batch import")?;
        prefix.push_str(body);
        parent = name;
    }
    Ok((batch, prefix))
}

impl Prepared {
    fn build(batch: Batch, prefix: String, dir: &Path) -> Result<Self> {
        let names: Vec<_> = batch
            .units
            .iter()
            .map(|(name, _)| format!("{name}.olean"))
            .collect();
        batch.build(dir)?;
        let mut images = Vec::new();
        for name in names {
            let mut image = tempfile::tempfile()?;
            io::copy(&mut File::open(dir.join(&name))?, &mut image)?;
            images.push((name, image));
        }
        Ok(Self { prefix, images })
    }

    fn restore(&mut self, dir: &Path) -> Result<()> {
        for (name, image) in &mut self.images {
            image.rewind()?;
            io::copy(image, &mut File::create_new(dir.join(name))?)?;
        }
        Ok(())
    }
}

pub(crate) fn run(work: &Path, file: &Path) -> Result<Option<String>> {
    // Leave module builds, client proofs, direct replay of standalone files
    // and deliberate mutations of generated certificates on the normal path.
    let search = match file.file_name().and_then(|s| s.to_str()) {
        Some("Probe.lean") => true,
        Some("Certificate.lean" | "CompareSearch.lean" | "Comparison.lean") => false,
        _ => return Ok(None),
    };
    if file.parent() != Some(work) {
        return Ok(None);
    }
    let source = fs::read_to_string(file)?;
    if !source.starts_with("import Std\n\n-- Coverage.lean\n") {
        return Ok(None);
    }
    let scratch = tempfile::tempdir_in(work)?;
    let root = scratch.path();
    let entry = root.join("TestBody.lean");
    let mut loaded = if search { &SEARCH } else { &PROOF }
        .lock()
        .map_err(|_| "poisoned test dependency lock")?;
    let code = if let Some(model) = loaded.as_mut() {
        let Some(code) = candidate(&source, &model.prefix) else {
            return Ok(None);
        };
        model.restore(root)?;
        code
    } else {
        let (batch, prefix) = plan(search)?;
        let Some(code) = candidate(&source, &prefix) else {
            return Ok(None);
        };
        *loaded = Some(Prepared::build(batch, prefix, root)?);
        code
    };
    drop(loaded);
    fs::write(&entry, code)?;
    // Use a different name so the body always takes the uncached path.
    // Keep diagnostic spans in the original source for verification retries.
    crate::invoke_lean(root, &entry, &[])
        .map(Some)
        .map_err(|error| {
            error
                .to_string()
                .replace(
                    entry.to_string_lossy().as_ref(),
                    file.to_string_lossy().as_ref(),
                )
                .into()
        })
}

#[test]
fn only_the_exact_library_is_factored_out() -> Result<()> {
    use super::{preamble, probe_preamble, Model};
    for (search, canonical) in [
        (false, preamble(Model::Standalone, false)?),
        (true, probe_preamble(Model::Standalone, false)?),
    ] {
        let (_, prefix) = plan(search)?;
        assert_eq!(prefix, canonical);
        let body = "\nopen Primitive\nexample : True := by trivial\n#print axioms Nat.add";
        let original = format!("{canonical}{body}");
        let reduced = candidate(&original, &prefix).expect("standard model prefix");
        assert!(reduced.ends_with(body));
        assert_eq!(reduced.lines().count(), original.lines().count());
        let altered = original.replacen("-- Coverage.lean", "-- Another.lean", 1);
        assert!(candidate(&altered, &prefix).is_none());
        assert!(candidate(&format!("{canonical}-- extra{body}"), &prefix).is_none());
    }
    Ok(())
}

#[test]
fn restored_images_are_private_copies() -> Result<()> {
    use std::io::Write;
    let mut image = tempfile::tempfile()?;
    image.write_all(b"original")?;
    let mut prepared = Prepared {
        prefix: String::new(),
        images: vec![("Example.olean".into(), image)],
    };
    let first = tempfile::tempdir()?;
    prepared.restore(first.path())?;
    fs::write(first.path().join("Example.olean"), b"overwritten")?;
    assert!(prepared.restore(first.path()).is_err());
    let second = tempfile::tempdir()?;
    prepared.restore(second.path())?;
    assert_eq!(fs::read(second.path().join("Example.olean"))?, b"original");
    Ok(())
}
