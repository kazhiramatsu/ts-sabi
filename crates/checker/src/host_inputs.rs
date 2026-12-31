//! The inputs of a Program as its host names them.

use std::sync::{Arc, Mutex, PoisonError};

use rustc_hash::FxHashMap;
use tsc_diagnostics::TextSnapshot;
use tsc_program::JsonValue;
use tsc_types::{JsStr, JsString};

type HostInputTable = FxHashMap<JsString, Arc<TextSnapshot>>;

/// Every input of a Program by its normalized path, excluded and host-only
/// rows included: the paths are the resolver's set of host paths. Programs
/// that differ in the text of a file (tsgo `ReuseProgram`) share the table.
#[derive(Clone, Default)]
pub(crate) struct HostInputs {
    table: Arc<HostInputTable>,
    /// The inputs with another text than the table's.
    replaced: Vec<(JsString, Arc<TextSnapshot>)>,
    /// The manifests read for a module specifier that no Program parsed,
    /// each read once (tsgo asks the Program's package.json cache): a
    /// completion asks for the same few for every export it offers.
    manifests: Arc<Mutex<FxHashMap<JsString, Arc<JsonValue>>>>,
}

impl HostInputs {
    pub(crate) fn new(table: HostInputTable) -> Self {
        Self {
            table: Arc::new(table),
            replaced: Vec::new(),
            manifests: Arc::default(),
        }
    }

    /// The table the inputs share, for the paths and the memory report: a
    /// replaced input has its earlier text there.
    pub(crate) fn table(&self) -> &Arc<HostInputTable> {
        &self.table
    }

    /// Every input's path, in no order.
    pub(crate) fn paths(&self) -> impl Iterator<Item = &JsString> + '_ {
        self.table.keys()
    }

    pub(crate) fn contains(&self, path: JsStr<'_>) -> bool {
        self.table.contains_key(path.as_bytes())
    }

    pub(crate) fn get(&self, path: JsStr<'_>) -> Option<&Arc<TextSnapshot>> {
        self.replaced
            .iter()
            .find(|(replaced, _)| replaced.as_js() == path)
            .map(|(_, snapshot)| snapshot)
            .or_else(|| self.table.get(path.as_bytes()))
    }

    /// The input at `path` read again. No manifest is one: a Program whose
    /// JSON files changed is built anew, so the manifests stay.
    pub(crate) fn replace(&mut self, path: JsString, snapshot: Arc<TextSnapshot>) {
        debug_assert!(self.table.contains_key(path.as_bytes()));
        debug_assert!(!path.ends_with(".json"));
        match self.replaced.iter_mut().find(|(old, _)| *old == path) {
            Some((_, old)) => *old = snapshot,
            None => self.replaced.push((path, snapshot)),
        }
    }

    /// The package reader's value of the manifest `file_name`, whose text is
    /// `snapshot`.
    pub(crate) fn manifest(
        &self,
        file_name: JsStr<'_>,
        snapshot: &Arc<TextSnapshot>,
    ) -> Arc<JsonValue> {
        let mut manifests = self
            .manifests
            .lock()
            .unwrap_or_else(PoisonError::into_inner);
        if let Some(value) = manifests.get(file_name.as_bytes()) {
            return Arc::clone(value);
        }
        let value = Arc::new(JsonValue::Object(
            tsc_program::read_package_json_object_from_snapshot(file_name, snapshot),
        ));
        manifests.insert(file_name.to_owned(), Arc::clone(&value));
        value
    }

    #[cfg(test)]
    pub(crate) fn table_mut(&mut self) -> &mut HostInputTable {
        Arc::make_mut(&mut self.table)
    }
}

#[cfg(test)]
#[path = "../tests/unit/host_inputs/tests.rs"]
mod tests;
