//! The JSDoc comments of a TypeScript file, parsed when they are first read
//! (tsgo ast.go `Node.JSDoc` and `SourceFile.resolveJSDoc`, parser/jsdoc.go
//! `parseJSDocForNode`).
//!
//! A type check reads no comment of a TypeScript file but those with a
//! `@see` or `@link` tag, which the file's parse attaches to their hosts. Of
//! the others the parse only marks the host
//! ([`Node::has_lazy_js_doc`](crate::Node::has_lazy_js_doc)). When one is
//! read, it becomes a tree of its own, published at identities the file does
//! not have, so that a node of it is read as any other
//! ([`published_node`](crate::nodes::published_node)).

use std::sync::{PoisonError, RwLock, RwLockReadGuard};

use rustc_hash::FxHashMap;
use tsc_types::IdentityDomain;

use crate::arena::SyntaxLeases;
use crate::placement::lease_counts;
use crate::{NodeArena, NodeArrayId, NodeId, SourceFile};

/// tsgo `SourceFile.jsdocCache` of the comments its parse left out. It
/// follows from the text, so a copy starts empty and all compare equal.
#[derive(Default)]
pub struct LazyJsDoc(RwLock<Parsed>);

#[derive(Default)]
struct Parsed {
    /// Each host's comments.
    lists: FxHashMap<NodeId, NodeArrayId>,
    /// The trees that hold them.
    trees: Vec<NodeArena>,
}

impl LazyJsDoc {
    fn read(&self) -> RwLockReadGuard<'_, Parsed> {
        self.0.read().unwrap_or_else(PoisonError::into_inner)
    }
}

impl Clone for LazyJsDoc {
    fn clone(&self) -> Self {
        Self::default()
    }
}

impl PartialEq for LazyJsDoc {
    fn eq(&self, _other: &Self) -> bool {
        true
    }
}

impl std::fmt::Debug for LazyJsDoc {
    fn fmt(&self, f: &mut std::fmt::Formatter<'_>) -> std::fmt::Result {
        f.write_str("LazyJsDoc")
    }
}

impl SourceFile {
    /// tsgo `Node.JSDoc`: the JSDoc comments of `host`, parsed now if the
    /// file's parse left them out. [`Node::js_doc`](crate::Node::js_doc) is
    /// tsgo's `Node.EagerJSDoc`.
    pub fn js_doc(&self, host: NodeId) -> Option<NodeArrayId> {
        let node = self.arena.node(host);
        if !node.has_lazy_js_doc() {
            return node.js_doc();
        }
        if let Some(&list) = self.lazy_js_doc.read().lists.get(&host) {
            return Some(list);
        }
        self.parse_lazy_js_doc(|parsed| {
            // Another thread may have parsed them since.
            if parsed.lists.contains_key(&host) {
                Vec::new()
            } else {
                vec![host]
            }
        });
        self.lazy_js_doc.read().lists.get(&host).copied()
    }

    /// Parse all the comments the file's parse left out, for a reader of the
    /// whole file: one tree holds them.
    pub fn parse_all_js_doc(&self) {
        self.parse_lazy_js_doc(|parsed| {
            self.arena
                .node_ids()
                .filter(|&id| {
                    self.arena.node(id).has_lazy_js_doc() && !parsed.lists.contains_key(&id)
                })
                .collect()
        });
    }

    fn parse_lazy_js_doc(&self, hosts: impl FnOnce(&Parsed) -> Vec<NodeId>) {
        let mut parsed = self
            .lazy_js_doc
            .0
            .write()
            .unwrap_or_else(PoisonError::into_inner);
        let hosts = hosts(&parsed);
        if hosts.is_empty() {
            return;
        }
        let (mut tree, mut lists) = crate::parser::parse_js_doc_of(self, &hosts);
        let leases = self.lease_lazy_js_doc(&tree);
        let first_list = leases.arrays.range().start();
        for list in &mut lists {
            *list = NodeArrayId::new(list.index() - tree.array_base() + first_list);
        }
        let relocation = tree
            .identity_relocation(&leases)
            .expect("the leases have the tree's counts");
        tree.apply_identity_relocation(relocation, leases)
            .expect("a comment's tree names no other tree");
        for (&host, &list) in hosts.iter().zip(&lists) {
            tree.set_js_doc_parent(list, host);
            parsed.lists.insert(host, list);
        }
        parsed.trees.push(tree);
    }

    /// Identities for `tree`, none of them also in a private tree of this
    /// file (which has its identities from no domain).
    fn lease_lazy_js_doc(&self, tree: &NodeArena) -> SyntaxLeases {
        let domain = IdentityDomain::new();
        let lease = |counts| lease_counts(&domain, counts).expect("identities for a comment");
        let counts = tree.record_counts();
        if self.arena.is_published() {
            return lease(counts);
        }
        // The private tree's identities start at its bases.
        let ends = self.arena.record_ends();
        let mut passed = vec![lease(ends)];
        loop {
            let leases = lease(counts);
            let ranges = [
                &leases.nodes,
                &leases.arrays,
                &leases.array_items,
                &leases.texts,
            ];
            if std::iter::zip(ranges, ends).all(|(lease, end)| lease.range().start() >= end) {
                return leases;
            }
            passed.push(leases);
        }
    }
}

#[cfg(test)]
#[path = "../tests/unit/lazy_js_doc/tests.rs"]
mod tests;
