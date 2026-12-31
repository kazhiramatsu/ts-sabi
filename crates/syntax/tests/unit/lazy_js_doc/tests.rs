use tsc_types::{IdentityDomain, NodeFlags};

use crate::{
    for_each_child, parse_source_file, NodeId, ParseOptions, ScriptKind, SourceFile, SyntaxKind,
};

const TEXT: &str =
    "/** Adds.\n * @param {number} x the summand\n * @returns {typeof import('m')} it */\n\
                    function f(x) {}\n\
                    /** @deprecated use {@link f} */\nexport const a = 1;\n\
                    /** first */ /** @deprecated second */\nclass C {\n  /** m */\n  m() {}\n}\n";

fn parse(script_kind: ScriptKind) -> SourceFile {
    parse_source_file(
        if script_kind == ScriptKind::Js {
            "a.js"
        } else {
            "a.ts"
        },
        TEXT,
        ParseOptions {
            script_kind,
            ..ParseOptions::default()
        },
        None,
    )
}

fn host(source: &SourceFile, kind: SyntaxKind) -> NodeId {
    source
        .arena
        .node_ids()
        .find(|&id| source.arena.node(id).kind == kind)
        .expect("the host")
}

/// The comments of a host: every node's kind, text and depth.
fn comments(source: &SourceFile, host: NodeId) -> Vec<(SyntaxKind, &str, usize)> {
    fn walk<'s>(
        source: &'s SourceFile,
        id: NodeId,
        parent: NodeId,
        depth: usize,
        out: &mut Vec<(SyntaxKind, &'s str, usize)>,
    ) {
        let node = source.arena.node(id);
        assert_eq!(node.parent, Some(parent));
        assert!(NodeFlags::from_bits(node.flags).contains(NodeFlags::JS_DOC));
        let text = &source.text()[node.pos as usize..node.end as usize];
        out.push((node.kind, text, depth));
        for_each_child(&source.arena, node, |child| {
            walk(source, child, id, depth + 1, out);
            false
        });
    }
    let mut out = Vec::new();
    let list = source.js_doc(host).expect("the host's comments");
    for &comment in source.arena.node_array(list).nodes {
        walk(source, comment, host, 0, &mut out);
    }
    out
}

const HOSTS: [SyntaxKind; 4] = [
    SyntaxKind::FunctionDeclaration,
    SyntaxKind::VariableStatement,
    SyntaxKind::ClassDeclaration,
    SyntaxKind::MethodDeclaration,
];

#[test]
fn a_typescript_comment_is_parsed_when_it_is_first_read() {
    let source = parse(ScriptKind::Ts);
    // tsgo withJSDoc: only the comments with a `@see` or `@link` tag are
    // parsed with the file.
    let lazy = HOSTS.map(|kind| {
        let node = source.arena.node(host(&source, kind));
        assert_ne!(node.js_doc().is_some(), node.has_lazy_js_doc());
        node.has_lazy_js_doc()
    });
    assert_eq!(lazy, [true, false, true, true]);
    // The scanner's text scan marks a deprecated host all the same.
    let deprecated = HOSTS.map(|kind| {
        NodeFlags::from_bits(source.arena.node(host(&source, kind)).flags)
            .contains(NodeFlags::DEPRECATED)
    });
    assert_eq!(deprecated, [false, true, true, false]);

    let function = host(&source, SyntaxKind::FunctionDeclaration);
    let nodes = source.arena.len();
    let list = source.js_doc(function).expect("a comment");
    assert_eq!(source.js_doc(function), Some(list));
    assert_eq!(source.arena.len(), nodes);
    let comment = source.arena.node_array(list).nodes[0];
    assert!(!source.arena.contains_node(comment));
    // A host without a comment.
    let parameter = host(&source, SyntaxKind::Parameter);
    assert_eq!(source.js_doc(parameter), None);
}

#[test]
fn a_comment_parsed_later_is_the_comment_parsed_with_its_file() {
    // A JavaScript file's comments are parsed with the file.
    let javascript = parse(ScriptKind::Js);
    let expected = HOSTS.map(|kind| comments(&javascript, host(&javascript, kind)));
    let of_class = expected[2].iter().filter(|(.., depth)| *depth == 0);
    assert_eq!(of_class.count(), 2);

    let one_by_one = parse(ScriptKind::Ts);
    let at_once = parse(ScriptKind::Ts);
    at_once.parse_all_js_doc();
    // A copy of a file parses its comments itself.
    let copy = at_once.clone();
    let mut published = at_once.clone();
    published
        .relocate_into_identity_domain(&IdentityDomain::new())
        .expect("identities");
    for source in [&one_by_one, &at_once, &copy, &published] {
        for (kind, expected) in HOSTS.into_iter().zip(&expected) {
            assert_eq!(&comments(source, host(source, kind)), expected);
        }
    }
}
