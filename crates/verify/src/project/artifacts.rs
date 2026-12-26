//! Save or compare the exact ES module bytes bound to the certificate.
use super::{output::Output, valid_name};
use crate::Result;
use std::{
    collections::BTreeMap,
    ffi::OsString,
    fs,
    io::{Read, Write},
    path::{Path, PathBuf},
};

type Files<'a> = BTreeMap<OsString, &'a [u8]>;

// Validate the entire snapshot before creating anything. Each module must
// name one file directly under the destination, even for internal callers.
fn files(modules: &[Output]) -> Result<Files<'_>> {
    if modules.is_empty() {
        return Err("empty JavaScript project".into());
    }
    let mut files = Files::new();
    for m in modules {
        if !valid_name(&m.name) || m.text.trim().is_empty() {
            return Err(format!("invalid JavaScript module {:?}", m.name).into());
        }
        let name = OsString::from(format!("{}.js", m.name));
        if files.insert(name, m.text.as_bytes()).is_some() {
            return Err(format!("duplicate JavaScript module {:?}", m.name).into());
        }
    }
    Ok(files)
}

fn destination(dir: &Path) -> Result<PathBuf> {
    // A trailing slash or '/.' can make even symlink_metadata follow a link.
    let dir: PathBuf = dir.components().collect();
    if let Some(parent) = dir.parent().filter(|p| !p.as_os_str().is_empty()) {
        if !parent.symlink_metadata()?.is_dir() {
            return Err(
                format!("expected a regular parent directory: {}", parent.display()).into(),
            );
        }
    }
    Ok(dir)
}

fn compare(dir: &Path, mut expected: Files<'_>) -> Result<()> {
    if !dir.symlink_metadata()?.is_dir() {
        return Err(format!("expected a regular JavaScript directory: {}", dir.display()).into());
    }
    // Enumerating the directory catches extra files and case changes even
    // on filesystems where opening a differently cased name would succeed.
    for entry in fs::read_dir(dir)? {
        let entry = entry?;
        let name = entry.file_name();
        let Some(bytes) = expected.remove(&name) else {
            return Err(format!("unexpected JavaScript project file {name:?}").into());
        };
        if !entry.file_type()?.is_file() {
            return Err(format!("expected a regular JavaScript file {name:?}").into());
        }
        let mut contents = Vec::new();
        fs::File::open(entry.path())?
            .take(bytes.len() as u64 + 1)
            .read_to_end(&mut contents)?;
        if contents != bytes {
            return Err(format!("{name:?} differs from the freshly emitted module").into());
        }
    }
    if let Some(name) = expected.keys().next() {
        return Err(format!("missing JavaScript project file {name:?}").into());
    }
    Ok(())
}

pub(crate) fn check(dir: &Path, modules: &[Output]) -> Result<()> {
    compare(&destination(dir)?, files(modules)?)
}

/// Call only after successful verification and any requested replay.
pub(crate) fn save(dir: &Path, modules: &[Output]) -> Result<()> {
    let dir = destination(dir)?;
    let expected = files(modules)?;
    let builder = &mut fs::DirBuilder::new();
    #[cfg(unix)]
    std::os::unix::fs::DirBuilderExt::mode(builder, 0o700);
    builder.create(&dir)?;
    // Never truncate a file or remove a directory on an I/O error. Another
    // process might have added its own files since the exclusive creation.
    for (name, bytes) in &expected {
        fs::File::create_new(dir.join(name))?.write_all(bytes)?;
    }
    compare(&dir, expected)
}

#[cfg(test)]
mod tests {
    use super::*;

    fn module(name: &str, text: &str) -> Output {
        Output {
            name: name.into(),
            text: text.into(),
            offset: 0,
        }
    }

    const LIB: &str = "export const 値 = (x) => x;\r\n";
    const MAIN: &str = "import { 値 } from './lib-1.js';\nexport const run = (x) => 値(x);\n";

    fn pair() -> [Output; 2] {
        [module("lib-1", LIB), module("main", MAIN)]
    }

    #[test]
    fn saves_exact_bytes_and_never_reuses_a_destination() -> Result<()> {
        let temp = tempfile::tempdir()?;
        let dir = temp.path().join("project");
        assert!(check(&dir, &pair()).is_err());
        save(&dir, &pair())?;
        assert_eq!(fs::read(dir.join("lib-1.js"))?, LIB.as_bytes());
        assert_eq!(fs::read(dir.join("main.js"))?, MAIN.as_bytes());
        let mut modules = pair();
        modules.reverse();
        check(&dir, &modules)?;
        assert!(save(&dir, &modules).is_err());
        fs::write(dir.join("main.js"), "user data")?;
        assert!(save(&dir, &pair()).is_err());
        assert_eq!(fs::read(dir.join("main.js"))?, b"user data");
        let empty = temp.path().join("empty");
        fs::create_dir(&empty)?;
        assert!(save(&empty, &pair()).is_err());
        assert!(fs::read_dir(empty)?.next().is_none());
        Ok(())
    }

    #[test]
    fn rejects_bad_snapshots_before_writing() -> Result<()> {
        let temp = tempfile::tempdir()?;
        let dir = temp.path().join("project");
        assert!(save(&dir, &[]).is_err());
        for bad in [
            "",
            "..",
            "../outside",
            "/absolute",
            "nested/name",
            r"..\outside",
            "main",
        ] {
            assert!(
                save(&dir, &[module("main", MAIN), module(bad, LIB)]).is_err(),
                "{bad}"
            );
            assert!(!dir.try_exists()?);
        }
        assert!(save(&dir, &[module("empty", " \r\n")]).is_err());
        assert!(fs::read_dir(temp.path())?.next().is_none());
        Ok(())
    }

    #[test]
    fn requires_the_same_names_and_bytes() -> Result<()> {
        let temp = tempfile::tempdir()?;
        let dir = temp.path().join("project");
        let lib = dir.join("lib-1.js");
        save(&dir, &pair())?;
        fs::write(dir.join("extra"), "")?;
        assert!(check(&dir, &pair()).is_err());
        fs::remove_file(dir.join("extra"))?;
        for changed in [
            LIB.trim_end().as_bytes(),
            LIB.replace("\r\n", "\n").as_bytes(),
            LIB.replace("=> x", "=> y").as_bytes(),
            &[0xff],
            format!("{LIB} ").as_bytes(),
        ] {
            fs::write(&lib, changed)?;
            assert!(check(&dir, &pair()).is_err());
        }
        fs::remove_file(&lib)?;
        assert!(check(&dir, &pair()).is_err());
        fs::write(dir.join("Lib-1.js"), LIB)?;
        assert!(check(&dir, &pair()).is_err());
        fs::remove_file(dir.join("Lib-1.js"))?;
        fs::create_dir(lib)?;
        assert!(check(&dir, &pair()).is_err());
        Ok(())
    }

    #[cfg(unix)]
    #[test]
    fn rejects_links_even_if_the_target_bytes_match() -> Result<()> {
        use std::os::unix::fs::symlink;
        let temp = tempfile::tempdir()?;
        let dir = temp.path().join("project");
        let link = temp.path().join("link");
        symlink(&dir, &link)?;
        assert!(save(&link, &pair()).is_err());
        assert!(!dir.try_exists()?);
        save(&dir, &pair())?;
        for path in [link.clone(), link.join(""), link.join(".")] {
            assert!(check(&path, &pair()).is_err());
            assert!(save(&path, &pair()).is_err());
        }
        assert!(save(&link.join("child"), &pair()).is_err());
        assert!(!dir.join("child").try_exists()?);
        let original = temp.path().join("original.js");
        let lib = dir.join("lib-1.js");
        fs::rename(&lib, &original)?;
        symlink(&original, lib)?;
        assert!(check(&dir, &pair()).is_err());
        assert_eq!(fs::read(original)?, LIB.as_bytes());
        Ok(())
    }
}
