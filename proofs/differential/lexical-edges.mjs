import { runLean } from "./runner.mjs";

if (process.argv.length !== 2) throw Error("This check takes no arguments.");
const cases = new Map();
let unsupported = 0;

function encode(value) {
  if (value === undefined) return "undef";
  if (value === null) return "null";
  if (typeof value === "bigint") return "i:" + value;
  if (typeof value === "boolean") return "b:" + value;
  if (typeof value === "string") return "s:" + value.split("").map(ch => ch.charCodeAt(0)).join(",");
  if (typeof value !== "number") throw Error("Unexpected value");
  if (Number.isNaN(value)) return "n:nan";
  if (Object.is(value, -0)) return "n:-z";
  const bits = Buffer.alloc(8);
  bits.writeDoubleBE(Math.abs(value));
  return "n:" + (value < 0 ? "-" : "") + bits.readBigUInt64BE();
}


// Only the closed fragments constructed below reach this function.
function add(body, skip = false) {
  const source = "function test(){" + body + "}";
  if (cases.has(source)) return;
  let expected;
  if (skip) {
    // Valid tagged calls and automatic semicolon insertion are outside
    // this reader. Confirm syntax without evaluating the generated call.
    new Function('"use strict";' + source);
    unsupported++;
    expected = "rejected";
  } else {
    try {
      const fn = new Function('"use strict";' + source + "return test();");
      expected = encode(fn());
    } catch (error) {
      if (error instanceof SyntaxError) expected = "rejected";
      else if (error instanceof TypeError || error instanceof RangeError) expected = error.name;
      else throw error;
    }
  }
  cases.set(source, expected);
}
const tick = String.fromCharCode(96);
const tpl = x => tick + x + tick;
const hole = x => "$" + "{" + x + "}";
const literal = x => add("return " + tpl(x) + ";");
const lines = ["\r", "\n", "\r\n", "\u2028", "\u2029"];
const words = ["0", "1", "x", "\\n", "\\0", "\\8", "\\x", "\\x0", "\\u00", "\\u{A",
  "\\u{", "\\u{110000}", "\\uD800", "\\uDFFF", "$", "{", "}", "'", '"', "😀", "\\", "/*", "//"];
for (const line of lines) {
  for (const first of words) for (const last of ["", "0", "1", "41", "}", "F}", "x", hole("1")]) {
    literal(first + line + last);
    literal(first + "\\" + line + last);
  }
  for (const sep of [line, "/* " + line + " */", "//" + tick + line]) {
    add("return " + sep + tpl("x") + ";", true);
    add("return " + sep + "1;", true);
    add("return " + tpl(hole("1" + sep + "+2")) + ";");
    add("return " + tpl(hole("1// " + tick + " }" + line + "+2")) + ";");
  }
}
for (const c of ["\u0085", "\u200B", "\uFEFF", "\u00A0", "\t", " ", "\n"]) {
  for (const sep of [c, "/* " + c + " */", "/*x*/" + c + "/*y*/"]) {
    for (const op of ["<", ">", "?"]) {
      const other = op === "?" ? "?" : "=";
      add("return 1" + op + sep + other + "2;");
      add("return " + tpl(hole("1" + op + sep + other + "2")) + ";");
    }
    add("return 1" + sep + "+2;");
    add("return 1 <" + sep + "2;");
    add("return false ?" + sep + ".5 : 1;");
    add("return " + tpl(hole("1" + sep + "+2")) + ";");
  }
  literal(c);
  add("return '" + c + "';");
}
for (let n = 0; n <= 10; n++) {
  const slashes = "\\".repeat(n);
  for (const s of [hole("2n"), hole("1n / 0n"), tick, "u0041", "0", "1", "xFF", "\\", "$"]) {
    literal(slashes + s);
  }
}
for (const op of ["&&", "||"]) {
  for (const [left, right] of [[op, "??"], ["??", op]]) {
    add("return false " + left + " true " + right + " 1;");
    add("return (false " + left + " true) " + right + " 1;");
    add("return false " + left + " (true " + right + " 1);");
  }
}
for (const tag of ["Boolean", "Math.abs", "(Boolean)", "null", "'x'", tpl("tag")]) {
  for (const sep of ["", " ", "/* comment */", "\n", "//" + tick + "\n"]) {
    add("return " + tag + sep + tpl("x") + ";", true);
    add("return " + tag + sep + tpl(hole("1n / 0n")) + ";", true);
  }
}
for (const fragment of ["1", "1n / 0n", "1n + 1", "'}'", "'{'", "'" + tick + "'", "1, 2"]) {
  for (const comment of ["/* }" + tick + " */", "/*}*/", "// }" + tick + "\n", "//\r\n"]) {
    literal(hole(comment + fragment + comment));
    literal(hole(fragment + comment));
  }
}
for (const name of ["null", "true", "false", "return", "typeof", "if", "function", "const", "this", "switch",
  "in", "delete", "void", "for", "class", "else", "new", "import", "export", "try", "with", "break", "case",
  "catch", "debugger", "default", "do", "enum", "extends", "finally", "instanceof", "super", "throw", "var",
  "while", "continue", "implements", "interface", "let", "package", "private", "protected", "public", "static",
  "yield", "eval", "arguments"]) {
  add("const " + name + " = 1; return " + name + ";");
  for (let i = 0; i < name.length; ++i) {
    const text = name.charCodeAt(i).toString(16);
    for (const escaped of ["\\u00" + text, "\\u{" + text + "}"]) {
      const n = name.slice(0,i) + escaped + name.slice(i+1);
      if (name === "return") add(n + " 1;");
      if (name === "typeof") add("return " + n + " 0;");
      if (name === "const") add(n + " j=1;return j;");
      if (name === "if") add(n + "(true)return 1;return 2;");
      if (name === "true" || name === "false" || name === "null") add("return " + n + ";");
      add("const " + n + "x = 2; return " + name + "x;");
    }
  }
}
for (const name of ["\\u0061", "\\u{61}", "a\\u0031", "v\\u3042", "\\u3042", "\\u{3042}", "\\u{200c}a",
  "\\uD800", "\\u002E", "\\u0074\\u0072\\u0075\\u0065", "\\u0031", "\\u005F", "\\u{110000}"]) {
  add("const " + name + " = 1; return " + name + ";");
}
for (const n of ["\\u0031", "1\\u0030", "1\\u006e", "1\\u0065\\u0033", "\\u002d1", "000", "01", "00.1", "1n", "00n"]) {
  add("return " + n + ";");
}
const linesIn = [...cases.keys()].map(s => Array.from(s, c => c.codePointAt(0)).join(" "));
const actual = runLean("Execute.lean", ["--scalars"], linesIn.join("\n") + "\n");
if (actual.length !== cases.size) throw Error("Lean output count mismatch");
let i = 0, rejected = 0, mismatches = 0;
for (const [source, expected] of cases) {
  const answer = actual[i++];
  if (answer !== expected) {
    if (++mismatches <= 12) console.error(JSON.stringify({source, expected, answer}));
  } else if (answer === "rejected") rejected++;
}
if (mismatches) throw Error(mismatches + " unexpected lexical results");
console.log(JSON.stringify({
  nodeVersion: process.version,
  total: cases.size,
  matched: cases.size - rejected,
  syntaxErrors: rejected - unsupported,
  unsupported,
}));
