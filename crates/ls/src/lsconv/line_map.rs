//! tsgo `ls/lsconv/linemap.go`: a text's lines as the protocol counts them.

/// tsgo `LSPLineMap`: where each line starts (a UTF-8 offset), with only
/// `\n`, `\r` and `\r\n` breaking lines, and whether the text is ASCII.
#[derive(Clone, Debug, Default, Eq, PartialEq)]
pub struct LspLineMap {
    pub line_starts: Vec<usize>,
    pub ascii_only: bool,
}

impl LspLineMap {
    /// tsgo `ComputeLSPLineStarts`.
    pub fn new(text: &str) -> Self {
        let bytes = text.as_bytes();
        let mut line_starts = Vec::with_capacity(memchr::memchr_iter(b'\n', bytes).count() + 1);
        line_starts.push(0);
        for index in memchr::memchr2_iter(b'\n', b'\r', bytes) {
            // The `\n` of `\r\n` ends the line.
            if !bytes[index..].starts_with(b"\r\n") {
                line_starts.push(index + 1);
            }
        }
        Self {
            line_starts,
            ascii_only: text.is_ascii(),
        }
    }

    /// tsgo `ComputeIndexOfLineStart`: the line `position` is on.
    pub fn index_of_line_start(&self, position: usize) -> usize {
        match self.line_starts.binary_search(&position) {
            Ok(line) => line,
            Err(0) => 0,
            Err(insertion) => insertion - 1,
        }
    }
}
