//! Witness terms and their corresponding JavaScript renderings.
use crate::program::{tags, Element, Program};
use crate::Result;

pub(super) fn text_samples(program: &Program) -> Vec<Vec<u16>> {
    let mut samples: Vec<_> = program.strings.iter().take(16).cloned().collect();
    // The result may be specified only by a length, prefix or suffix.
    // Try distinct answers with overlapping occurrences and equal length.
    for text in ["a", "b", "aa", "ab", "ba", "bb"] {
        let units = text.encode_utf16().collect();
        if !samples.contains(&units) {
            samples.push(units);
        }
    }
    samples
}

// Keep NaN separate from the ordered ranks. Every proposed numerical
// counterexample must be a representable binary64 input.
pub(super) fn number_samples(program: &Program) -> Vec<(String, String)> {
    let mut samples = vec![
        ("JSNumber.nan".to_string(), "NaN".to_string()),
        ("JSNumber.negZero".to_string(), "-0".to_string()),
    ];
    let one = 1f64.to_bits() as i64;
    let inf = f64::INFINITY.to_bits() as i64;
    let boundary = 9007199254740992f64.to_bits() as i64;
    for rank in [
        0,
        one,
        -one,
        inf,
        -inf,
        1,
        -1,
        0.5f64.to_bits() as i64,
        -(0.5f64.to_bits() as i64),
        boundary,
        -boundary,
        boundary + 1,
        inf - 1,
        1 - inf,
    ]
    .into_iter()
    .chain(program.numbers.iter().copied().take(16))
    {
        let bits = rank.unsigned_abs() | if rank < 0 { 1 << 63 } else { 0 };
        let value = match rank {
            n if n == inf => "Infinity".to_string(),
            n if n == -inf => "-Infinity".to_string(),
            _ => format!("{:?}", f64::from_bits(bits)),
        };
        samples.push((format!("(JSNumber.ord ({rank}))"), value));
    }
    samples
}

pub(super) fn union_samples(program: &Program, mask: u8) -> Result<Vec<(String, String)>> {
    // Try one representative of each tag first, then vary payloads.
    let mut all = Vec::new();
    for tag in tags(mask) {
        all.push((
            format!("(representative .{tag})"),
            example(tag)?.to_string(),
        ));
    }
    for tag in tags(mask) {
        match tag {
            "num" => all.extend(
                number_samples(program)
                    .into_iter()
                    .map(|(term, js)| (format!("(Value.num {term})"), js)),
            ),
            "str" => all.extend(
                program
                    .strings
                    .iter()
                    .skip(1)
                    .take(15)
                    .map(|s| (format!("(Value.str {s:?})"), display_text(s))),
            ),
            "bool" => all.push(("(Value.bool true)".into(), "true".into())),
            "big" => {
                for n in [1, -1, 2, -2] {
                    all.push((format!("(Value.big ({n}))"), format!("{n}n")));
                }
                for n in program.literals.keys().take(8) {
                    all.push((format!("(Value.big {n})"), format!("{n}n")));
                }
            }
            "sym" => all.push(("(Value.sym 1)".into(), "Symbol.for(\"ts-verify:1\")".into())),
            _ => {}
        }
    }
    Ok(all)
}

pub(super) fn array_samples(program: &Program, element: Element) -> Vec<(String, String)> {
    let items = match element {
        Element::Bool => ["false", "true"]
            .into_iter()
            .map(|v| (v.into(), v.into()))
            .collect(),
        Element::Text => program
            .strings
            .iter()
            .take(12)
            .map(|s| (format!("{s:?}"), display_text(s)))
            .collect(),
        Element::Number => number_samples(program),
        Element::Big => [0, 1, -1, 2, -2]
            .into_iter()
            .map(|i| (format!("({i} : Int)"), format!("{i}n")))
            .collect(),
        Element::Record(id) => program.records[id].samples(id),
    };
    let mut samples = vec![("[]".into(), "[]".into())];
    for (term, value) in &items {
        samples.push((format!("[{term}]"), format!("[{value}]")));
    }
    for (a, x) in items.iter().take(6) {
        for (b, y) in items.iter().take(6) {
            samples.push((format!("[{a}, {b}]"), format!("[{x}, {y}]")));
        }
    }
    samples
}

pub(super) fn example(tag: &str) -> Result<&'static str> {
    Ok(match tag {
        "str" => "\"\"",
        "num" => "0",
        "big" => "0n",
        "sym" => "Symbol.for(\"ts-verify:0\")",
        "bool" => "false",
        "null" => "null",
        "undef" => "undefined",
        _ => return Err("unexpected primitive".into()),
    })
}

pub(crate) fn display_text(units: &[u16]) -> String {
    if let Ok(s) = String::from_utf16(units) {
        return format!("{s:?}");
    }
    let escaped: String = units.iter().map(|u| format!("\\u{u:04x}")).collect();
    format!("\"{escaped}\"")
}
