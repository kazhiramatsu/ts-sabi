use super::*;
use std::sync::Mutex;

/// A sink that keeps the paths in write order and fails for one of them.
#[derive(Default)]
struct Paths {
    written: Mutex<Vec<String>>,
    failing: Option<&'static str>,
}

impl crate::SharedOutputSink for Paths {
    fn write_shared(
        &self,
        artifact: EmitArtifact,
    ) -> Result<EmitWriteDisposition, crate::EmitIoError> {
        let path = artifact.path().to_string_lossy().into_owned();
        let failed = self.failing == Some(path.as_str());
        self.written.lock().unwrap().push(path);
        if failed {
            return Err(crate::EmitIoError::new(
                crate::EmitIoOperation::WriteFile,
                artifact.path(),
                "refused",
            ));
        }
        Ok(EmitWriteDisposition::Written)
    }
}

impl Paths {
    fn take(&self) -> Vec<String> {
        std::mem::take(&mut *self.written.lock().unwrap())
    }
}

fn text(path: &str, artifact: impl Fn(JsString, EmitCallbackText) -> EmitArtifact) -> EmitArtifact {
    artifact(path.into(), EmitCallbackText::from(path))
}

fn javascript() -> Vec<EmitArtifact> {
    vec![
        EmitArtifact::javascript_map("/a.js.map", String::new(), None),
        text("/a.js", |path, text| {
            EmitArtifact::javascript(path, text, false, None, EmitTextMetadata::default())
        }),
    ]
}

fn declaration() -> Vec<EmitArtifact> {
    vec![text("/a.d.ts", |path, text| {
        EmitArtifact::declaration(path, text, false, None, EmitTextMetadata::default())
    })]
}

fn paths(writes: &[ArtifactWrite]) -> Vec<String> {
    writes
        .iter()
        .map(|write| write.path.to_string_lossy().into_owned())
        .collect()
}

#[test]
fn a_declaration_printed_first_is_written_after_the_javascript() {
    let sink = Paths::default();
    let writes = UnitWrites::new(&sink);
    writes.write_declaration(declaration());
    assert!(sink.take().is_empty(), "the JavaScript is not written yet");
    let javascript = writes.write_javascript(javascript());
    assert_eq!(sink.take(), ["/a.js.map", "/a.js", "/a.d.ts"]);
    assert_eq!(paths(&javascript), ["/a.js.map", "/a.js"]);
    assert_eq!(paths(&writes.take_declaration()), ["/a.d.ts"]);
}

#[test]
fn a_declaration_printed_last_writes_itself() {
    let sink = Paths::default();
    let writes = UnitWrites::new(&sink);
    writes.write_javascript(javascript());
    assert_eq!(sink.take(), ["/a.js.map", "/a.js"]);
    writes.write_declaration(declaration());
    assert_eq!(sink.take(), ["/a.d.ts"]);
    assert_eq!(paths(&writes.take_declaration()), ["/a.d.ts"]);
}

#[test]
fn a_unit_without_javascript_opens_its_declaration_and_lists_its_failed_write() {
    let sink = Paths {
        failing: Some("/a.d.ts"),
        ..Paths::default()
    };
    let writes = UnitWrites::new(&sink);
    writes.open_declaration();
    writes.write_declaration(declaration());
    let mut diagnostics = DiagnosticList::default();
    let listed = writes
        .take_declaration()
        .into_iter()
        .filter_map(|write| written_path(write, &mut diagnostics))
        .count();
    assert_eq!((listed, diagnostics.len()), (0, 1));
}
