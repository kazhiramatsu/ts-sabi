//! What tsgo's `SourceFile` derives from its tree on first use and keeps as
//! long as the file (ast.go: `nameTableOnce`, `declarationMapMu`; its parser
//! fills the module references). The language service and the checker fill
//! the cells.

use std::collections::BTreeMap;
use std::sync::OnceLock;

use tsc_diagnostics::JsString;

use crate::NodeId;

/// tsgo `SourceFile.GetNameTable`: each identifier's (and name-like
/// literal's) text, with its position when it occurs once (tsgo's `-1` is
/// `None`).
pub type NameTable = BTreeMap<String, Option<u32>>;

/// tsgo `SourceFile.GetDeclarationMap`: a file's declarations by name. A
/// symbol search reads every name of every file, so the names are one text.
#[derive(Debug, Default)]
pub struct DeclarationMap {
    names: String,
    declarations: Vec<NodeId>,
    /// Where each name and its declarations end.
    ends: Vec<(u32, u32)>,
}

impl DeclarationMap {
    pub fn new(names: &BTreeMap<String, Vec<NodeId>>) -> Self {
        let mut map = Self {
            names: String::with_capacity(names.keys().map(String::len).sum()),
            declarations: Vec::with_capacity(names.values().map(Vec::len).sum()),
            ends: Vec::with_capacity(names.len()),
        };
        for (name, declarations) in names {
            map.names.push_str(name);
            map.declarations.extend_from_slice(declarations);
            map.ends.push((
                u32::try_from(map.names.len()).expect("a file's names fit its text"),
                u32::try_from(map.declarations.len()).expect("a file's nodes fit u32"),
            ));
        }
        map
    }

    pub fn iter(&self) -> impl Iterator<Item = (&str, &[NodeId])> {
        let mut start = (0, 0);
        self.ends.iter().map(move |&end| {
            let entry = (
                &self.names[start.0 as usize..end.0 as usize],
                &self.declarations[start.1 as usize..end.1 as usize],
            );
            start = end;
            entry
        })
    }
}

/// What tsgo's `collectExternalModuleReferences` records on a file.
#[derive(Clone, Debug, Default, Eq, PartialEq)]
pub struct ModuleReferences {
    /// tsgo `SourceFile.Imports()`: module specifier literals, in tsgo's order.
    pub imports: Vec<NodeId>,
    /// tsgo `SourceFile.ModuleAugmentations`: augmentation names.
    pub module_augmentations: Vec<NodeId>,
    /// tsgo `SourceFile.AmbientModuleNames`.
    pub ambient_module_names: Vec<JsString>,
}

/// The module names a program resolves for a file, in the order of their
/// resolutions: its imports, then its augmentations.
#[derive(Debug, Default)]
pub struct ModuleNames {
    pub imports: Vec<NodeId>,
    pub augmentations: Vec<NodeId>,
}

/// A lazily derived value of a `SourceFile`. It follows from the tree, so a
/// copy starts empty and every cell compares equal. The value is boxed so
/// that it adds only a pointer to every `SourceFile` value.
pub struct DerivedCell<T>(OnceLock<Box<T>>);

impl<T> DerivedCell<T> {
    pub fn get_or_init(&self, init: impl FnOnce() -> T) -> &T {
        self.0.get_or_init(|| Box::new(init()))
    }
}

impl<T> Default for DerivedCell<T> {
    fn default() -> Self {
        Self(OnceLock::new())
    }
}

impl<T> Clone for DerivedCell<T> {
    fn clone(&self) -> Self {
        Self::default()
    }
}

impl<T> PartialEq for DerivedCell<T> {
    fn eq(&self, _other: &Self) -> bool {
        true
    }
}

impl<T> std::fmt::Debug for DerivedCell<T> {
    fn fmt(&self, f: &mut std::fmt::Formatter<'_>) -> std::fmt::Result {
        f.write_str("DerivedCell")
    }
}
