import { mkdirSync, mkdtempSync, readFileSync, rmSync, writeFileSync } from "node:fs";
import { tmpdir } from "node:os";
import { join } from "node:path";
import { compiler, run, runLean } from "./runner.mjs";

if (process.argv.length !== 2) throw Error("This check takes no arguments.");

// Compile and execute controlled pairs only. The third argument is the
// known minimum counterexample length in UTF-16 units, null for equivalence.
const cases = [];
function add(left, right, shortest = null, op = "===") {
  const ts = "export function f(text: string): boolean { return " + left + ".test(text); }\n" +
    "function f_ensures(s: string, result: boolean): boolean { return result " + op +
    " " + right + ".test(s); }\n";
  cases.push({ ts, shortest });
}
add("/^(?:a|b)*$/", "/^[ab]*$/");
add("/^\\d{2,4}$/", "/^[0-9][0-9][0-9]?[0-9]?$/");
add("/^.$/s", "/^[\\s\\S]$/");
add("!/(?:ab)+?/", "/ab/", null, "!==");
add("/^.$/", "/^[^]$/", 1);
add("/^😀$/", "/^[😀]$/", 1);
add("/^a*$/", "/^a+$/", 0);
add("/^ab+$/", "/ab+/", 3);
add("/^😀$/", "/^\\uD83D\\uDE00$/");
add("/^[😀]$/", "/^[\\uD83D\\uDE00]$/");
add("/^😀+$/", "/^\\uD83D\\uDE00+$/");
add("/^.$/", "/^[^\\n\\r\\u2028\\u2029]$/");
add("/^.$/s", "/^[\\D\\d]$/");
add("/\\w/", "/[a-zA-Z_0-9]/");
add("/\\W/", "/[^a-zA-Z_0-9]/");
add("/\\s/", "/[\\u0009-\\u000D \\u00A0\\u1680\\u2000-\\u200A\\u2028\\u2029\\u202F\\u205F\\u3000\\uFEFF]/");
add("/\\S/", "/[^\\s]/");
add("/^\\x61\\x62$/", "/^ab$/");
add("/[\\b]/", "/\\x08/");
add("/\\0/", "/\\u0000/");
add("/\\cZ/", "/\\x1a/");
add("/\\t|\\n|\\r|\\f|\\v/", "/[\\x09-\\x0d]/");
add("/\\//", "/[/]/");
add("/[\\-a-z]/", "/[a-z-]/");
add("/[\\[\\]\\\\]/", "/\\[|\\]|\\\\/");
add("/\\^\\$\\./", "/\\x5e\\x24\\x2e/");
add("/[]/", "/a^/");
add("/^$/", "!/[^]/");
add("/(?:a|)*b/", "/a*b/");
add("/^(a?)*$/", "/^a*$/");
add("/^(a|aa)*$/", "/^a*$/");
add("/^a|b$/", "/^(?:a|b)$/", 2);
add("/^a$/", "/^a\\n?$/", 2);
add("/(ab)+/", "/ab/");
add("/b^a/", "/[]/");
add("/^$|a/", "/^$|[a]/");
add("/a{0}/", "/(?:)/");
add("/^a{2,}?$/", "/^aaa*$/");
add("/^a{1,3}?$/", "/^aa?a?$/");
add("/\\uD800/", "/\\uDFFF/", 1);
add("/[^\\u0000-\\ufffe]/", "/\\uffff/");
add("/[\\u0000-\\uffff]/", "/./s");
add("/^..$/s", "/^.$/s", 1);
add("/^(?:x|y)+$/", "/^[xy]*$/", 0);
add("/^(\\w+|\\d*)$/", "/^\\w*$/");
add("!!/^ab$/", "!/^ab$/", null, "!==");
for (let k = 0; k <= 12; k++) {
  add("/^a{" + k + "}$/", "/^" + "a".repeat(k) + "$/");
  add("/^a{0," + k + "}$/", "/^a{0," + (k + 1) + "}$/", k + 1);
}


// Exercise the same input on both sides of the Unicode switch. In
// particular, a surrogate pair may update one matcher twice and the other
// once. A lone high surrogate is flushed at end of input or before a
// non-trail unit.
add("/^😀+$/u", "/^(?:\\uD83D\\uDE00)+$/");
add("/^.$/su", "/^(?:[\\uD800-\\uDBFF][\\uDC00-\\uDFFF]|[^])$/");
add("/^ab$/m", "/(?:^|[\\n\\r\\u2028\\u2029])ab(?:$|[\\n\\r\\u2028\\u2029])/");
add("/^[\\u{1F600}-\\u{1F64F}]$/u", "/^\\uD83D[\\uDE00-\\uDE4F]$/");
add("/^.$/su", "/^.$/s", 2);
add("/^a$/m", "/^a$/", 2);
add("/\\uD800/u", "/\\uD800/", 2);
add("/\\uDC00/u", "/\\uDC00/", 2);
add("/^\\uD800$/u", "/^\\uD800$/");
add("/^\\uDC00$/u", "/^\\uDC00$/");
add("/\\uD800/u", "/\\u{D800}/u");
add("/^\\uD800x$/u", "/^\\uD800x$/");
add("/^\\uD800\\uD801\\uDC00$/u", "/^\\uD800\\u{10400}$/u");
add("/^\\uD83D\\uDE00+$/u", "/^😀+$/u");
add("/^[\\uD83D\\uDE00]$/u", "/^😀$/u");
add("/^[😀]$/u", "/^[😀]$/", 1);
add("/^\\u{D83D}\\u{DE00}$/u", "/[]/");
add("/^\\uD83D\\u{DE00}$/u", "/[]/");
add("/^\\u{D83D}\\uDE00$/u", "/[]/");
add("/^[\\u{D83D}\\u{DE00}]$/u", "/^[\\uD83D\\uDE00]$/");
add("/^[^\\u0000-\\uFFFF]$/u", "/^[\\uD800-\\uDBFF][\\uDC00-\\uDFFF]$/");
add("/^[\\u{10000}-\\u{10FFFF}]$/u", "/^[^\\u0000-\\uFFFF]$/u");
add("/^[\\u{0}-\\u{10FFFF}]$/u", "/^.$/us");
add("/^.$/u", "/^.$/", 2);
add("/^$/mu", "/^$/m");
add("/^ab$/mu", "/^ab$/m");
add("/^😀$/um", "/^😀$/m");
add("/^😀$/um", "/^😀$/u", 3);
add("/^.$/ums", "/^.$/smu");
add("/^\\r$^\\n$/m", "/\\r\\n/", 3);
add("/^$^/m", "/^$/m");
add("/^$\\n/m", "/^\\n/m");
add("/^x$/m", "/^x$/", 2);
add("/^\\n$/m", "/^\\n$/", 2);
add("/\\r^\\n/m", "/\\r\\n/");
add("/\\r$\\n/m", "/\\r\\n/");
add("/\\r$^\\n/m", "/\\r\\n/");
add("/^\\u2028$/um", "/^\\u2028$/m");
add("/^\\u2029$/um", "/^\\u2029$/m");
const points = [0x10000, 0x10001, 0x103ff, 0x10400, 0x1f5ff, 0x1f600, 0x1f64f, 0x20000, 0x10fffe, 0x10ffff];
const unit = n => "\\u" + n.toString(16).padStart(4, "0");
const point = n => "\\u{" + n.toString(16) + "}";
for (const cp of points) {
  const str = String.fromCodePoint(cp);
  const normal = "/^" + point(cp) + "$/u";
  add(normal, "/^" + unit(str.charCodeAt(0)) + unit(str.charCodeAt(1)) + "$/");
  add(normal, "/[]/", 2);
}
for (const first of [0x10000, 0x1f400, 0x20000, 0x10f800]) {
  const low = first + 1018, high = first + 1029;
  const h = String.fromCodePoint(low).charCodeAt(0);
  const range = "/^[" + point(low) + "-" + point(high) + "]$/u";
  add(range, "/^(?:" + unit(h) + "[\\uDFFA-\\uDFFF]|" + unit(h + 1) + "[\\uDC00-\\uDC05])$/");
  add(range, "/^[" + point(low) + "-" + point(high - 1) + "]$/u", 2);
}

// Word boundaries classify adjacent characters. A non-Unicode matcher
// also sees the interior split of a surrogate pair.
add("/\\b/u", "/\\w/");
add("/\\bcat\\b/u", "/(?:^|\\W)cat(?:$|\\W)/u");
add("/\\Bcat\\B/", "/\\wcat\\w/");
add("/^\\b[0-9]+\\b$/mu", "/^\\d+$/m");
add("/\\bcat\\b/", "/cat/", 4);
// The empty-match engine divergence for /\\B/u has its own regexp-boundary.mjs.
add("/\\b/", "/\\B/", 0);
add("/^\\b$/", "/[]/");
add("/^\\B$/", "/^$/");
add("/[\\b]/", "/\\x08/");
add("/[\\B]/", "/B/");
add("/\\b\\B/", "/[]/");
add("/\\B\\b/", "/[]/");
add("/^\\B.$/u", "/^[^\\w\\n\\r\\u2028\\u2029]$/u");
add("/^\\b.$/u", "/^\\w$/u");
add("/\\b😀\\b/u", "/\\w😀\\w/u");
add("/\\B😀\\B/u", "/(?:^|\\W)😀(?:$|\\W)/u");
add("/^\\b_a\\b$/m", "/^_a$/m");
add("/\\b\\d+\\b/u", "/(?:^|\\W)\\d+(?:$|\\W)/u");
add("/\\b\\w*\\b/", "/\\w/");
add("/a\\Bb/", "/ab/");
add("/a\\bb/", "/[]/");
add("/(?:\\b)*a/", "/a/");
add("/^\\b(?:(?:a|b)+)\\b$/u", "/^[ab]+$/u");

const inputs = [[]];
for (const n of [0, 1, 7, 8, 9, 10, 11, 12, 13, 14, 26, 32, 33, 36, 45, 46, 47, 48, 49, 57,
    58, 64, 65, 90, 91, 92, 93, 94, 95, 96, 97, 98, 99, 120, 121, 122, 123, 133, 160, 0x1680,
    0x1fff, 0x2000, 0x200a, 0x200b, 0x2028, 0x2029, 0x202a, 0x202f, 0x205f, 0x3000, 0xd7ff,
    0xd800, 0xd83d, 0xdbff, 0xdc00, 0xde00, 0xdfff, 0xe000, 0xfeff, 0xfffe, 0xffff]) inputs.push([n]);
const alphabet = [0, 10, 48, 97, 98, 0xd83d, 0xde00];
for (const x of alphabet) for (const y of alphabet) inputs.push([x,y]);
for (let n = 0; n < 32; n++) inputs.push([97,98,97,98,97].map((x, i) => 97 + ((n >> i) & 1)));
for (let k = 2; k <= 14; k++) inputs.push(Array(k).fill(97));
inputs.push([94,36,46], [0xd83d,0xde00,0xde00], [48,49,50], [48,49,50,51], [48,49,50,51,52],
  [0,97,98], [97,98,0], [0,97,98,0], [97,10], [97,13,10], [97,0x2028], [97,0x2029]);


for (const cp of points) {
  const s = String.fromCodePoint(cp);
  const h = s.charCodeAt(0), l = s.charCodeAt(1);
  inputs.push([h,l], [h], [l], [h,h,l], [h,l,l], [h,l,h,l], [h,120], [120,h,l], [h,l,10]);
}
for (const first of [0x10000, 0x1f400, 0x20000, 0x10f800]) {
  for (let k = 1017; k <= 1030; k++) {
    const s = String.fromCodePoint(first + k);
    inputs.push([s.charCodeAt(0), s.charCodeAt(1)]);
  }
}
for (const n of [10, 13, 0x2028, 0x2029]) {
  inputs.push([n,n], [n,97,n], [97,n,98], [110,n,97,98,n,120], [n,0xd83d,0xde00,n],
    [13,10], [97,13,10], [13,10,97], [n,0xd800,n], [n,0xdfff,n]);
}

for (const s of ["cat", "cats", "acat", "a cat!", "!cat", "acatb", "_cat_", "_a", "_a\n", "\n_a",
    "é", "éaé", "a😀b", "😀a", "😀 ", "😀😀", "0😀0", "0\ud800\udc000", "\0cat\0", "A_3", "a0"])
  inputs.push(Array.from({ length: s.length }, (_, i) => s.charCodeAt(i)));

const dir = mkdtempSync(join(tmpdir(), "ts-verify-regexp-"));
try {
  const empty = join(dir, "empty");
  mkdirSync(empty);
  const input = join(dir, "units.txt");
  writeFileSync(input, inputs.map(xs => xs.join(",") || "-").join("\n"));
  const stems = cases.map(({ ts }, i) => {
    const stem = join(dir, "case" + i);
    writeFileSync(stem + ".ts", ts);
    return stem;
  });
  run(compiler, ["--ignoreConfig", "--strict", "--noResolve", "--noEmitOnError", "--removeComments",
    "--target", "esnext", "--module", "esnext", "--moduleDetection", "force", "--typeRoots", empty,
    ...stems.map(stem => stem + ".ts")]);
  const modeled = runLean("RegExpCases.lean", [input, ...stems]);
  const actual = [];
  let failures = 0;
  for (const [i, stem] of stems.entries()) {
    const { ts, shortest } = cases[i];
    const js = readFileSync(stem + ".js", "utf8") + "\nexport { f_ensures };\n";
    const { f, f_ensures } = await import("data:text/javascript;base64," + Buffer.from(js).toString("base64"));
    const observe = xs => {
      const text = String.fromCharCode(...xs);
      const out = f(text), wanted = f_ensures(text, true);
      if (f_ensures(text, out) !== (out === wanted)) throw Error("invalid Boolean postcondition " + ts);
      return (out ? "1" : "0") + (wanted ? "1" : "0");
    };
    const observations = inputs.map(observe).join("");
    if (shortest === null) {
      actual.push("ok " + observations);
    } else {
      const word = JSON.parse(modeled[i].split(" ")[0]);
      if (!Array.isArray(word) || word.length !== shortest ||
        word.some(x => !Number.isInteger(x) || x < 0 || x > 65535)) throw Error("wrong witness length " + ts);
      const bits = observe(word);
      if (bits[0] === bits[1]) throw Error("spurious witness " + ts);
      actual.push(JSON.stringify(word) + " " + bits + " " + observations);
      failures++;
    }
  }
  if (actual.length !== modeled.length) throw Error("RegExp decision count mismatch");
  for (const [i, value] of actual.entries()) {
    if (value !== modeled[i]) throw Error(cases[i].ts + "\nLean " + modeled[i] + "\nNode " + value);
  }
  console.log("Node " + process.version + " and Lean agreed on " + inputs.length * cases.length +
    " string observations across " + cases.length + " pairs, including replay of " +
    failures + " shortest witnesses.");
} finally {
  rmSync(dir, { recursive: true, force: true });
}
