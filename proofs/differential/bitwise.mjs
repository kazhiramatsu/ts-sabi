import { runLean } from "./runner.mjs";

if (process.argv.length !== 2) throw Error("This check takes no arguments.");

// Only the closed expressions assembled here are executed. Lean independently
// parses the same source and checks its machine against its compositional run.
const cases = new Map();
function add(expression) {
  const source = "function test(){return " + expression + ";}";
  if (cases.has(source)) return;
  const run = new Function('"use strict";' + source + "return test();");
  try {
    const value = run();
    let expected;
    if (typeof value === "bigint") expected = "i:" + value;
    else if (typeof value === "boolean") expected = "b:" + value;
    else if (typeof value === "number") {
      const bytes = Buffer.alloc(8);
      bytes.writeDoubleBE(Math.abs(value));
      expected = Number.isNaN(value) ? "n:nan" : Object.is(value, -0) ?
        "n:-z" : "n:" + (value < 0 ? "-" : "") + bytes.readBigUInt64BE();
    } else throw Error("Unexpected result for " + source);
    cases.set(source, expected);
  } catch (error) {
    if (!(error instanceof RangeError || error instanceof TypeError)) throw error;
    cases.set(source, error.name);
  }
}

const numbers = ["NaN", "Infinity", "-Infinity", "0", "-0", "0.5", "-0.5",
  "5e-324", "-5e-324", "1", "-1", "31.75", "-31.75", "32", "33", "-33",
  "2147483647", "2147483648", "-2147483649", "4294967295", "4294967296",
  "4294967297", "-4294967297", "9007199254740991", "9007199254740993",
  "-9007199254740995", "1.7976931348623157e308", "-1.7976931348623157e308",
  "null", "undefined", "true", "false"];
const integers = ["0n", "1n", "-1n", "2n", "-2n", "3n", "-5n", "31n", "-31n", "32n",
  "-32n", "63n", "-63n", "64n", "-64n", "129n", "-129n", "0xFFFFFFFFFFFFFFFFn",
  "0x10000000000000000n", "-18446744073709551617n", "0xFF00FF00FF00FF00FF00FFn",
  "-1606938044258990275541962092341162602522202993782792835301377n"];
const operations = ["&", "|", "^", "<<", ">>", ">>>"];
for (const x of [...numbers, ...integers]) {
  add("~" + x);
  add("~~" + x);
}
for (const x of numbers) for (const y of numbers) {
  for (const op of operations) add([x, op, y].join(" "));
}
for (const x of integers) for (const y of integers) {
  for (const op of ["&", "|", "^", ">>>"]) add([x, op, y].join(" "));
  // Bound just the size of concrete JS observations, including negative shifts.
  const n = BigInt(y.slice(0, -1));
  if (-129n <= n && n <= 129n) {
    add(x + " << " + y);
    add(x + " >> " + y);
  }
  if (-5n <= n && n <= 64n) add("(" + x + ") ** " + y);
}
for (const x of ["0n", "1n", "-1n", "5n", "(1n / 0n)"]) {
  for (const y of ["NaN", "-0", "true", "null", "(false * 1n)"]) {
    for (const op of [...operations, "**"]) {
      add(["(" + x + ")", op, y].join(" "));
      add(["(" + y + ")", op, x].join(" "));
    }
  }
}
for (const a of [...operations, "+", "-", "*", "**", "===", "<", "&&", "||"]) {
  for (const b of [...operations, "+", "-", "*", "**", "===", "<", "&&", "||"]) {
    if (![a,b].some(op => operations.includes(op) || op === "**")) continue;
    add(["3n", a, "2n", b, "1n"].join(" "));
    if (![a, b].includes("**")) add(["-4", a, "3", b, "1"].join(" "));
  }
}
for (const expr of ["2n**3n**2n", "(-2n)**3n**2n", "(-3n)**-1n", "2n**- -2n",
    "1n<<-1n", "-1n>>-1n", "~~~1n", "~~-1.5", "5n & 7n | 5n & ~7n",
    "0n**0n", "1n>>>0n", "0n && 0n**-1n", "true ? 1n : 2n ** -1n",
    "1n << 2n + 1n >> 1n", "(1n + 1) ** (1n / 0n)", "(1n / 0n) ** (1n + 1)"]) add(expr);

const modeled = runLean("Execute.lean", [], [...cases.keys()].join("\n") + "\n");
if (modeled.length !== cases.size) throw Error("Lean output length mismatch");
let i = 0;
for (const [source, expected] of cases) {
  const actual = modeled[i++];
  if (actual !== expected) throw Error(source + " Lean " + actual + ", Node " + expected);
}
console.log("Node " + process.version + " and Lean agreed on " + cases.size + " bitwise and exponentiation cases.");
