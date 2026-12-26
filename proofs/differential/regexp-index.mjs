import { mkdirSync, mkdtempSync, readFileSync, rmSync, writeFileSync } from "node:fs";
import { tmpdir } from "node:os";
import { join } from "node:path";
import { compiler, run, runLean } from "./runner.mjs";

if (process.argv.length !== 2) throw Error("This check takes no arguments.");

// Only compile and execute these controlled templates. In particular the
// reader is given the unmodified emitted source, before instrumentation.
const literals = [
  "/a+?/g", "/😀|x/uy", "/a{1,3}/g", "/x*/g", "/^ab$/my",
  "/a/g", "/a/y", "/a/gy", "/a+/g", "/a+?/y", "/a*/g", "/a*?/g",
  "/a|aa/g", "/aa|a/g", "/(?:ab|a)b/g", "/(?:a|ab)b/g", "/(aa|a)+/g",
  "/(a|aa)+?/y", "/a{0,3}?/g", "/a{0,3}/g", "/a{1,3}?/g", "/a{2,}/g",
  "/(?:|a)*/g", "/(?:|a)?/g", "/(?:|a){0,2}/g", "/(?:|a){1,3}/g",
  "/(?:|a){1,3}?/g", "/(?:|a)+?/g", "/(?:a?)*b/g", "/a*ab/y",
  "/(?:)/g", "/(?:)/uy", "/$/g", "/^/y", "/^/gu", "/^/gm", "/$/gm",
  "/./gu", "/./gyu", "/./g", "/./y", "/./gsu", "/.{1,2}/gmsu",
  "/😀+/gu", "/😀+/gy", "/\\u{1F600}/uy", "/\\uD83D/gu", "/\\uDE00/g",
  "/[^]/ug", "/\\r$^\\n/gm", "/\\d+?/g", "/\\s+/gm", "/[a-b]*/y",
  "/\\b\\w+\\b/gu", "/\\b/g", "/\\B/g", "/\\b/y", "/\\B\\w/uy", "/\\B\\w/uym",
  "/\\b😀\\b/gu", "/[\\b]/gu", "/\\b\\d+\\b/g", "/\\B[a-z]/g", "/^\\b\\w+\\b$/gm",
  "/(?=😀)/uy", "/a(?=b(?!c))b/g", "/(?=a)/gy", "/(?=.)/gu", "/(?!.)/gs",
  "/a(?=b)/y", "/(?:a(?=b)|ab)/g", "/(?:ab|a(?=b))/g", "/a*(?=ab)/g",
  "/a*?(?=ab)/gy", "/(?=a|b)b/g", "/(?=a(?!b))a/g", "/(?!(?!a))/g",
  "/(?=a$)/gm", "/^a(?=\\b)/gm", "/\\b(?=\\w)/gu", "/(?=😀)./gu",
  "/a*$|b/y", "/a{2,3}b|a/g", "/(?:a$|a.)/gum",
  "/(?<=a)b/y", "/(?<=(ab|a)+)c/g", "/(?<=😀)x/uy", "/(?<!a)b/gy",
  "/(?<=a)b/g", "/(?<=ab)/g", "/(?<!b)/y", "/(?<=^a+)b$/gm",
  "/(?<=a|b)(?<!a)b/g", "/(?=a(?<=a)b)/gy", "/(?<=a)b(?=c)/y", "/a(?=b(?<=ab)c)b/g",
  "/(a)(?<=^a)(b)/g", "/(a|b)(?<=b)a/y", "/(?<=\\b)a/g", "/(?<=a\\B)b/g",
  "/(?<=a{1,3})b/g", "/(?<=a*)b/gy", "/(?<!a*)b/g", "/(?<=a$)\\n/gm",
  "/(?<=😀)x/gu", "/(?<=.)x/usg", "/(?<!.)x/usy", "/(?<=^.)x/gu",
  "/\\b\\w+\\b/giu", "/s/gi", "/s/igu", "/k/gyui", "/[^a-z]/igy", "/[A-Z]+?/ig",
  "/(?<=s)k/igu", "/s(?=k)/giuy", "/^k$/migu", "/(?<=😀)s/giu", "/[😀-🙏]/iuy", "/K+/gui",
];
const starts = [0, 1, 2, 3, 7, 16, -1, -0, NaN, Infinity, -Infinity, 1.75, -1.5, Number.MAX_SAFE_INTEGER];
const words = [
  "A", "AB", "Abb", "B", "s", "S", "ſ", "k", "K", "K", "ſK", "SK", "😀ſK", "ſ\nK", "ı", "İ", "I", "ß", "ẞ", "ſſ",
  "", "a", "b", "ab", "ba", "aaa", "aaab", "aabb", "abaa", "aabab", "xaaa", "abc",
  "a bb", "foo-bar", "a😀b", "Ø", "\b", "_", "_0", "1234", "1a2", " \n", "a\n", "\nab\n", "a\r\nb", "a\u2028b", "\u2029", "😀", "😀x",
  "a😀", "😀😀", "\ud83d", "\ude00", "\ud83d\ud83d\ude00", "\ude00\ud83d", "\0a",
];
const cases = literals.map((literal, i) => {
  const count = i === 0 ? 2 : i < 5 ? 1 : 1 + (i % 3);
  const lower = i === 3 || i % 11 === 10 ? "0 < result" : i % 2 ? "result >= 0" : "0 <= result";
  const upper = i === 4 || i % 13 === 12 ? "result < input.length" : "result <= input.length";
  const correct = lower !== "0 < result" && upper === "result <= input.length";
  const ts = "export function f(text: string, start: number): number { const re = " + literal +
    "; re.lastIndex = start; " + "re.test(text); ".repeat(count) + "return re.lastIndex; }\n" +
    "function f_ensures(input: string, from: number, result: number): boolean { return " + lower +
    " && " + upper + "; }\n";
  return { literal, correct, ts };
});

const dir = mkdtempSync(join(tmpdir(), "ts-verify-regexp-index-"));
try {
  const empty = join(dir, "empty");
  mkdirSync(empty);
  const input = join(dir, "units.txt");
  writeFileSync(input, words.map(s =>
    Array.from({ length: s.length }, (_, i) => s.charCodeAt(i)).join(",") || "-").join("\n"));
  const stems = cases.map(({ ts }, i) => {
    const stem = join(dir, "case" + i);
    writeFileSync(stem + ".ts", ts);
    return stem;
  });
  run(compiler, ["--ignoreConfig", "--strict", "--noResolve", "--noEmitOnError", "--removeComments",
    "--target", "esnext", "--module", "esnext", "--moduleDetection", "force", "--typeRoots", empty,
    ...stems.map(stem => stem + ".ts")]);
  const modeled = runLean("RegExpIndexCases.lean", [input, ...stems]);
  const actual = [];
  for (const [i, stem] of stems.entries()) {
    const { literal, correct } = cases[i];
    const js = readFileSync(stem + ".js", "utf8") +
      "\nexport { f_ensures };\nexport function make() { return " + literal + "; }\n";
    const { f, f_ensures, make } = await import("data:text/javascript;base64," + Buffer.from(js).toString("base64"));
    actual.push(String(correct));
    if (!correct && f_ensures("", 0, f("", 0))) throw Error("spurious empty witness " + literal);
    for (const s of words) for (const start of starts) {
      const re = make();
      re.lastIndex = start;
      const a = re.test(s), end1 = re.lastIndex;
      const b = re.test(s), end2 = re.lastIndex;
      const locked = make();
      Object.defineProperty(locked, "lastIndex", { value: start, writable: false });
      let failure = "none";
      try { locked.test(s); } catch (e) { failure = e.name; }
      if (!Object.is(locked.lastIndex, start)) throw Error("read-only index changed");
      const out = f(s, start);
      const line = a + "@" + end1 + "," + b + "@" + end2 + "," + failure + "," + out + "," + f_ensures(s, start, out);
      if (line !== modeled[actual.length]) {
        throw Error(literal + " " + JSON.stringify(s) + " from " + start +
          ", Lean " + modeled[actual.length] + ", Node " + line);
      }
      actual.push(line);
    }
  }
  if (actual.length !== modeled.length || actual.some((value, i) => value !== modeled[i]))
    throw Error("RegExp lastIndex decisions or trace count differ");
  console.log("Node " + process.version + " and Lean agreed on " +
    cases.length * words.length * starts.length + " start/string combinations across " +
    cases.length + " strict modules, including read-only indices.");
} finally {
  rmSync(dir, { recursive: true, force: true });
}
