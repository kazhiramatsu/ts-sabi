import { mkdtempSync, mkdirSync, readFileSync, rmSync, writeFileSync } from "node:fs";
import { tmpdir } from "node:os";
import { join } from "node:path";
import { compare, compiler, run, runLean } from "./runner.mjs";

if (process.argv.length !== 2) throw Error("This check takes no arguments.");
const inputs = ["", "\0", "\ud800", "\udc00", "😀", "x\\\n", "\r\n", "$"+"{x}"];
const hole = "$"+"{x}";
const backtick = String.fromCharCode(96);
const literals = [
  "", hole, hole + hole, "\\" + hole, "\\\\" + hole, "\\" + backtick + hole,
  "\\n" + hole + "\\x41", "\\xG", "\\u{110000}", "\\8", "\\0", "a\r\nb\rc\nd",
  "\\\r\n" + hole + "\\\rZ", "\u2028" + hole + "\u2029", "😀" + hole + "🌐",
  "a" + hole + "b" + hole + "c", "\\uD800" + hole + "\\uDC00",
  "$" + "{x.concat('!')}" + hole, "/* ' */" + hole + "//", "a" + hole + "b" + "\\\\",
];
const dir = mkdtempSync(join(tmpdir(), "ts-raw-"));
try {
  const types = join(dir, "types");
  mkdirSync(types);
  const stems = literals.map((raw, i) => {
    const file = join(dir, "case" + i);
    const expr = "String.raw" + backtick + raw + backtick;
    writeFileSync(file + ".ts", "export function f(x: string): string { return " + expr + "; }\n");
    return file;
  });
  run(compiler, ["--ignoreConfig", "--strict", "--noEmitOnError", "--target", "esnext", "--module",
    "esnext", "--noResolve", "--typeRoots", types, ...stems.map(file => file + ".ts")]);
  const actual = [];
  for (const [i, file] of stems.entries()) {
    const code = readFileSync(file + ".js").toString("base64");
    const { f } = await import("data:text/javascript;base64," + code);
    for (const [j, input] of inputs.entries()) {
      const units = f(input).split("").map(c => c.charCodeAt(0));
      actual.push(i + "," + j + " [" + units.join(", ") + "]");
    }
  }
  compare(actual, runLean("RawTemplateCases.lean", stems), "raw template results in UTF-16 code units");
} finally {
  rmSync(dir, { recursive: true, force: true });
}
