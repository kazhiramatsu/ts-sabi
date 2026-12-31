use tsc_diagnostics::JsString;
use tsc_program::SourceFileId;

use crate::EmitHost;

use super::DeclarationPathResolver;

/// The declaration path of any source of a Program, computed when it is
/// asked for (tsgo's `host.GetOutputPathsFor(file, true)`): a function of the
/// source's name and the host's options. A forced path exists for every
/// source, emitted or not, JSON included.
#[derive(Clone, Copy)]
pub struct HostDeclarationPaths<'host> {
    host: &'host dyn EmitHost,
}

impl<'host> HostDeclarationPaths<'host> {
    pub const fn new(host: &'host dyn EmitHost) -> Self {
        Self { host }
    }
}

impl DeclarationPathResolver for HostDeclarationPaths<'_> {
    /// tsc-port: getOutputPathsFor @6.0.3
    /// tsc-hash: f3ef9e378ec2b224d2f434b49f6ffd2a9597e7cc102f504653c9027a49c5ebd2
    /// tsc-span: _tsc.js:116373-116387
    fn declaration_file_path(&self, source: SourceFileId) -> Option<JsString> {
        // The transform forces the path of its own directory
        // (_tsc.js:114541-114545).
        self.host
            .source_file(source)
            .map(|file| crate::plan::declaration_output_path(file.path(), self.host))
    }

    fn reference_target_path(&self, source: SourceFileId) -> Option<JsString> {
        // getReferencedFiles calls getOutputPathsFor(file, host, true), even
        // when declarations or this source's own emit are disabled. The
        // declaration root worker handles input .d.ts references before here.
        self.declaration_file_path(source)
    }
}
