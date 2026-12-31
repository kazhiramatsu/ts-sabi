use super::Printer;
use tsc_syntax::parse_source_file;

#[test]
fn the_text_and_the_line_table_agree_on_the_same_line() {
    // Every pair of character positions, between the `\r` and the `\n` of a
    // line break too: a line starts after `\n`, `\r\n`, a lone `\r`, U+2028
    // and U+2029, and not after another character that shares a separator's
    // first bytes.
    for text in [
        "",
        "a",
        "\n",
        "\r\n",
        "a\nb\r\nc\rd",
        "\r\r\n\n\r",
        "a\u{2028}b\u{2029}c\u{2027}d\u{2030}é😀\n",
    ] {
        let source = parse_source_file("lines.ts", text, Default::default(), None);
        let line = |position: usize| source.positions().line_of_byte(position as u32);
        let positions = || (0..=text.len()).filter(|&position| text.is_char_boundary(position));
        for first in positions() {
            for second in positions() {
                assert_eq!(
                    Printer::source_positions_are_on_same_line(&source, first, second),
                    line(first) == line(second),
                    "{text:?} {first} {second}"
                );
            }
        }
    }
}

#[test]
fn a_line_break_far_from_the_first_position_is_found() {
    for break_at in [254, 255, 256, 257, 1000] {
        for separator in ["\n", "\r\n", "\r", "\u{2028}"] {
            let text = format!("{}{separator}{}", " ".repeat(break_at), " ".repeat(600));
            let source = parse_source_file("lines.ts", &text, Default::default(), None);
            let next_line = break_at + separator.len();
            for second in [next_line - 1, next_line, text.len()] {
                assert_eq!(
                    Printer::source_positions_are_on_same_line(&source, 0, second),
                    second < next_line,
                    "{separator:?} at {break_at}, {second}"
                );
            }
            assert!(Printer::source_positions_are_on_same_line(
                &source,
                next_line,
                text.len()
            ));
        }
    }
}

#[test]
fn positions_outside_the_text_are_on_its_first_and_last_lines() {
    let source = parse_source_file("lines.ts", "a\nb", Default::default(), None);
    assert!(Printer::positions_are_on_same_line(&source, -1, 1));
    assert!(!Printer::positions_are_on_same_line(&source, -1, 2));
    assert!(Printer::positions_are_on_same_line(&source, 2, 9));
}
