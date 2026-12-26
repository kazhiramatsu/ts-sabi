import { mkdirSync, mkdtempSync, readFileSync, rmSync, writeFileSync } from "node:fs";
import { tmpdir } from "node:os";
import { join } from "node:path";
import { compiler, run, runLean } from "./runner.mjs";

if (process.argv.length !== 2) throw Error("This check takes no arguments.");

// Every controlled case runs through both RegExp.prototype.exec and
// String.prototype.match. The final optional argument is the independently
// expected shortest failing length in UTF-16 units.
const cases = [];
function add(regex, condition, spec, shortest = null, op = "===") {
  for (const expr of [regex + ".exec(text)", "text.match(" + regex + ")"]) {
    const ts = "export function f(text: string): number { return " + expr + "?.index ?? -1; }\n" +
      "function f_ensures(input: string, result: number): boolean { return (result " + condition + ") " +
      op + " " + spec + ".test(input); }\n";
    const atStart = condition === "=== 0" || condition === "!== 0";
    cases.push({ ts, atStart, shortest });
  }
}
add("/(?<tag>ab)c/", ">= 0", "/abc/");
add("/(?<token>a)b/m", "=== 0", "/^ab/");
add("/(?<=😀)(?<next>x)/u", "!== -1", "/😀x/u");
add("/(?<digits>[0-9]+)/", "=== -1", "!/\\d/");
add("/(?<marker>)/", "=== 0", "/(?:)/");
add("/(?<word>ab)c/", ">= 0", "/ab/", 2);
add("/(?<line>a)/m", "=== 0", "/^a/m", 2);
add("/(?<=😀)x/u", ">= 0", "/[]/", 3);
add("/(?<=\\uD800)x/u", ">= 0", "/[]/", 2);
add("/(?<first>a)(?<last>b)/", ">= 0", "/(?<whole>ab)/");
add("/(?<prefix>a|ab)b/", ">= 0", "/ab/");
add("/(?<x>a)+?b/", "!== -1", "/ab/");
add("/(?<x>a)*?b/", "=== 0", "/^a*b/");
add("/(a)(b)/", "< 0", "!/ab/");
add("/(?<a>a)/", "!== 0", "!/^a/");
add("/(?<a>a)/", "=== 0", "/a/", 2);
add("/(?<a>a)/", "=== 0", "/^a$/", 2);
add("/(?<name>\\w+)\\b/u", "< 0", "!/\\w/");
add("/(?<foo>ab)?c/", ">= 0", "/c/");
add("/ab(?=c)/", "=== 0", "/^abc/");
add("/(?=a)b/", "=== -1", "/(?:)/");
add("/(?<=a)b/", "=== 0", "/[]/");
add("/(?<!a)b/", "=== 0", "/^b/");
add("/(?<=a)b/", "=== 0", "/^ab/", 2);
add("/(?<__proto__>a)(?<_$2>b)/", "!== -1", "/ab/");
add("/(?<constructor>[(?<a>])/", ">= 0", "/[a?<>(]/");
add("/(?<pair>😀)/u", "=== 0", "/^😀/u");
add("/(?<lone>\\uD800)/u", ">= 0", "/\\uD800/", 2);
add("/^a/m", "=== 0", "/^a/");
add("/^x/m", ">= 0", "/^x/", 2);
add("/(?<letter>a)/", "=== -1", "/a/", null, "!==");
add("/(?<letter>a)/", "!== 0", "/^a/", null, "!==");
add("/(?<letter>a)/", ">= 0", "/a/", 0, "!==");
add("/[]/", "=== 0", "/(?:)/", 0);
add("/(?:)/", "=== 0", "/[]/", 0);

const words = ["", "a", "b", "x", "abc", "xabc", "ababc", "aba", "aab", "abb", "acab", "x12",
  "12", "a c", "cat", "Ø", "_0", "a\n", "\nab", "\r\nabc", "a\u2028b", "\u2029a", "\0x",
  "😀", "😀x", "x😀x", "😀😀", "😀abc", "0😀0", "\ud800", "\udc00", "\ud800x", "\ud800\udc00x",
  "\ud83d", "\ude00", "\ud83d\ud83d\ude00", "\ude00\ud83d", "(", ">", "?", "<"];
const alphabet = [0, 10, 97, 98, 120, 0xd800, 0xdc00];
for (const x of alphabet) for (const y of alphabet) words.push(String.fromCharCode(x, y));
for (let i = 0; i < 32; i++)
  words.push(Array.from({ length: 5 }, (_, j) => i & (1 << j) ? "a" : "b").join(""));

const dir = mkdtempSync(join(tmpdir(), "ts-verify-regexp-position-"));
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
  const modeled = runLean("RegExpPositionCases.lean", [input, ...stems]);
  if (modeled.length !== stems.length) throw Error("wrong position decision count");
  let failures = 0;
  for (const [i, stem] of stems.entries()) {
    const { ts, atStart, shortest } = cases[i];
    const js = readFileSync(stem + ".js", "utf8") + "\nexport { f_ensures };\n";
    const { f, f_ensures } = await import("data:text/javascript;base64," + Buffer.from(js).toString("base64"));
    function observe(s) {
      const index = f(s);
      if (!Number.isInteger(index) || Object.is(index, -0) || index < -1 || index > s.length)
        throw Error("invalid index " + ts);
      const actual = atStart ? index === 0 : index >= 0;
      // At zero both forms of the normalized observation are true.
      const wanted = f_ensures(s, 0);
      const pass = f_ensures(s, index);
      if (pass !== (actual === wanted)) throw Error("invalid postcondition " + ts);
      return index + ":" + actual + ":" + wanted + ":" + pass;
    }
    const observations = words.map(observe).join(",");
    let prefix = "ok";
    if (shortest !== null) {
      const units = JSON.parse(modeled[i].split(" ")[0]);
      if (!Array.isArray(units) || units.length !== shortest ||
          units.some(n => !Number.isInteger(n) || n < 0 || n > 65535)) throw Error("wrong witness " + ts);
      const trace = observe(String.fromCharCode(...units));
      if (!trace.endsWith(":false")) throw Error("spurious witness " + ts);
      prefix = JSON.stringify(units) + " " + trace;
      failures++;
    } else if (observations.split(",").some(line => !line.endsWith(":true"))) {
      throw Error("violated postcondition " + ts);
    }
    if (modeled[i] !== prefix + " " + observations)
      throw Error("position disagreement on " + ts + "\nLean " + modeled[i] + "\nNode " + prefix + " " + observations);
  }
  console.log("Node " + process.version + " and Lean agreed on " + words.length * cases.length +
    " match positions across " + cases.length + " modules, including replay of " + failures + " shortest witnesses.");
} finally {
  rmSync(dir, { recursive: true, force: true });
}
