import { mkdtempSync, rmSync, writeFileSync } from "node:fs";
import { tmpdir } from "node:os";
import { join } from "node:path";
import { Script } from "node:vm";
import { compare, runLean } from "./runner.mjs";

if (process.argv.length !== 2) throw Error("This check takes no arguments.");
const inputs = [-(2n ** 128n) - 1n, -7n, -1n, 0n, 1n, 4n, 9n, 2n ** 128n + 1n];
// Only generated, fixed test programs are executed. A classic Script
// avoids the strict-mode semantics of modules and direct eval.
const scripts = [];
for (const parent of [false, true]) {
  for (const own of [false, true]) {
    for (const mask of [undefined, true, false]) {
      const base = parent ? "{__proto__:null, value: x - 7n}" : "null";
      const props = ["__proto__: " + base];
      if (own) props.push("value: 2n * x + 1n");
      if (mask !== undefined) props.push("[Symbol.unscopables]: {__proto__:null, value:" + mask + "}");
      for (const body of [
        "value=value+3n;",
        "value=value-2n; value=-value;",
        "value=123n; value=value*4n; value=value+1n;",
        "value=2n*value-5n; value=value+value;"
      ]) {
        const result = own || parent ? "3n * value + box.value" : "value";
        const source = `function run(x) {
          let value = x;
          const box = { ${props.join(", ")} };
          with(box) { ${body} }
          return ${result};
        }
        function run_ensures(x,result) { return result === x + 3n; }`;
        scripts.push({ source, result });
      }
    }
  }
}

const dir = mkdtempSync(join(tmpdir(), "ts-verify-with-"));
try {
  const actual = [];
  const paths = scripts.map(({ source, result }, i) => {
    const path = join(dir, i + ".js");
    writeFileSync(path, source);
    const [run, post] = new Script(source + "\n[run, run_ensures]").runInNewContext();
    const trace = source.replace("return " + result + ";",
      "return [value, box.value, Object.hasOwn(box, 'value'), Object.getPrototypeOf(box)?.value];");
    const observe = new Script(trace + "\nrun").runInNewContext();
    for (const x of inputs) {
      const result = run(x);
      const values = [x, result, post(x, result), ...observe(x)];
      actual.push(values.map(String).join(" "));
    }
    return path;
  });
  compare(actual, runLean("WithCases.lean", paths), "with environment and prototype observations");
} finally {
  rmSync(dir, { recursive: true, force: true });
}
