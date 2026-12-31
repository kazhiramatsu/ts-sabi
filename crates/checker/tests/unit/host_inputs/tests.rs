use super::*;
use tsc_diagnostics::DocumentVersion;

fn text(text: &str) -> Arc<TextSnapshot> {
    TextSnapshot::new(text.to_owned(), DocumentVersion::default())
}

#[test]
fn a_replaced_input_is_read_anew_and_the_rest_is_shared() {
    let manifest = text(r#"{"name":"pkg"}"#);
    let first = HostInputs::new(
        [
            ("/p/a.ts".into(), text("one")),
            ("/p/b.ts".into(), text("b")),
            ("/p/package.json".into(), Arc::clone(&manifest)),
        ]
        .into_iter()
        .collect(),
    );
    let read = first.manifest("/p/package.json".into(), &manifest);

    let mut second = first.clone();
    second.replace("/p/a.ts".into(), text("two"));
    let mut third = second.clone();
    third.replace("/p/a.ts".into(), text("three"));
    third.replace("/p/b.ts".into(), text("bb"));

    let texts = |inputs: &HostInputs| {
        ["/p/a.ts", "/p/b.ts", "/p/c.ts"].map(|path| {
            inputs
                .get(path.into())
                .map(|snapshot| snapshot.text().to_owned())
        })
    };
    assert_eq!(texts(&first), [Some("one".into()), Some("b".into()), None]);
    assert_eq!(texts(&second), [Some("two".into()), Some("b".into()), None]);
    assert_eq!(
        texts(&third),
        [Some("three".into()), Some("bb".into()), None]
    );
    assert!(third.contains("/p/a.ts".into()) && !third.contains("/p/c.ts".into()));
    assert_eq!(third.paths().count(), 3);
    assert!(Arc::ptr_eq(first.table(), third.table()));
    assert!(Arc::ptr_eq(
        &read,
        &third.manifest("/p/package.json".into(), &manifest)
    ));
}
