//! Reachable parser nodes (including JSDoc attachments) and a separate
//! scanner inventory including trivia. Scanning can differ for regular expressions,
//! JSX and template substitutions. A lexical hit never qualifies as an AST hit.
use crate::Result;
use std::collections::{BTreeSet, HashSet};
use tsc_syntax::{
    for_each_child, parse_source_file, ParseOptions, ScriptKind, SyntaxKind as K, TokenScanner,
};

#[derive(Default, Debug)]
pub(super) struct Seen {
    pub ast: BTreeSet<K>,
    pub lexed: BTreeSet<K>,
    pub nodes: usize,
}

impl Seen {
    pub fn include(&mut self, file: &str, source: &str) -> Result<()> {
        let kind = ScriptKind::ensure_from_file_name(file);
        let parsed = parse_source_file(
            file,
            source,
            ParseOptions {
                script_kind: kind,
                ..Default::default()
            },
            None,
        );
        if let Some(error) = parsed
            .parse_diagnostics
            .first()
            .or(parsed.js_doc_diagnostics.first())
        {
            return Err(format!("{file}: {error:?}").into());
        }
        let arena = &parsed.arena;
        let mut stack = vec![parsed.root];
        let mut visited = HashSet::new();
        while let Some(id) = stack.pop() {
            if !visited.insert(id) {
                continue;
            }
            let node = arena.node(id);
            self.nodes += 1;
            self.ast.insert(node.kind);
            // The parser normalizes both JSX text tokens into JsxText,
            // retaining the original scanner classification in the payload.
            if node
                .as_jsx_text()
                .is_some_and(|x| x.contains_only_trivia_white_spaces)
            {
                self.lexed.insert(K::JsxTextAllWhiteSpaces);
            }
            if let Some(docs) = node.js_doc() {
                stack.extend_from_slice(arena.node_array(docs).nodes);
            }
            for_each_child(arena, node, |child| {
                stack.push(child);
                false
            });
        }
        // TokenScanner skips even a leading shebang in with_trivia mode.
        if !tsc_syntax::get_shebang(source).is_empty() {
            self.lexed.insert(K::ShebangTrivia);
        }
        let mut scanner = TokenScanner::with_trivia(&parsed, 0);
        loop {
            let token = scanner.scan();
            if token == K::EndOfFileToken {
                break;
            }
            self.lexed.insert(token);
        }
        Ok(())
    }
}

pub(super) fn inventory() -> impl Iterator<Item = K> {
    (0..K::Count.value()).map(|id| K::from_u16(id).expect("non-contiguous SyntaxKind"))
}

pub(super) fn group(k: K) -> &'static str {
    match k {
        K::Unknown | K::MissingDeclaration => "recovery",
        K::Bundle
        | K::SyntaxList
        | K::NotEmittedStatement
        | K::NotEmittedTypeElement
        | K::PartiallyEmittedExpression
        | K::CommaListExpression
        | K::SyntheticExpression
        | K::SyntheticReferenceExpression => "internal",
        _ if (K::FirstTriviaToken..=K::NonTextFileMarkerTrivia).contains(&k) => "trivia",
        _ if (K::FirstKeyword..=K::LastKeyword).contains(&k) => "keyword",
        _ if (K::FirstPunctuation..=K::LastPunctuation).contains(&k) => "punctuation",
        _ if k < K::FirstNode => "token",
        _ if (K::FirstJSDocNode..=K::LastJSDocNode).contains(&k) => "jsdoc",
        _ => "node",
    }
}
