import { mkdirSync, mkdtempSync, readFileSync, rmSync, writeFileSync } from "node:fs";
import { tmpdir } from "node:os";
import { join } from "node:path";
import { pathToFileURL } from "node:url";
import { compare, runLean } from "./runner.mjs";
import { inputs, nested, childNumber, withReducer, withBodies, compile, instrument } from "./jsx-support.mjs";

if (process.argv.length !== 2) throw Error("This check takes no arguments.");

const contracts = nested.replace("function Shift", `function Score_ensures(props: { value: bigint }, result: bigint): boolean {
    return result === 3n * props.value + 2n;
}

function Shift`) + `
function Shift_ensures(props: { value: bigint }, result: bigint): boolean {
    return result === props.value - 5n;
}
`;
const wrongScore = contracts.replace("3n * props.value", "4n * props.value");
const wrongShift = contracts.replace("result === props.value - 5n", "result === props.value - 1n");
const tree = "<Shift value={x}><Score value={x + 1n}/><Score value={2n}/></Shift>";
const bodies = withBodies(contracts);
const custom = "2n * a + 3n * " + childNumber + " + 1n";
const reduced = withReducer(bodies, custom)
  .replace("3n * props.value + 2n", "5n * props.value + 7n")
  .replace("result === props.value - 5n", "result === 13n * props.value + 3n");
const cases = [
  [tree, "442n * x + 1641n", "reducerContracts", reduced],
  [tree, "22n * x + 52n", undefined, withReducer(contracts, custom)],
  // The broken Shift body has a direct contract even when render only calls Score.
  ["<Score value={x}/>", "3n * x + 2n", undefined, bodies.replace("props.value - 1n", "props.value - 2n")],
  [tree, "10n * x + 13n", undefined, bodies.replace(
    "return <badge value={props.value}><small value={props.value + 2n}/></badge>;",
    "return props.value * 3n + 2n;")],
  [tree, "10n * x + 13n", undefined, bodies.replace(
    "return <row value={-props.value - 2n}><Score value={props.value - 1n}/></row>;",
    "return props.value - 5n;")],
  [tree, "10n * x + 13n", "bodyContracts", bodies],
  [tree, "10n * x + 13n", "bodyContractsBroken", bodies.replace("props.value - 1n", "props.value - 2n")],
  [tree, "10n * x + 13n", "contracts", contracts],
  [tree, "10n * x + 13n", "contractsBroken", wrongScore],
  [tree, "10n * x + 14n", "contractsMixed", wrongScore],
  ["<Score value={x}/>", "3n * x + 2n", "contractsUnusedBroken", wrongShift],
];
const names = ["Score", "Shift", "render"];
const exposed = "\nexport { Score, Shift, Score_ensures, Shift_ensures, render_ensures };\n";

// Run each postcondition intact. Read its RHS in a second, instrumented
// copy to compare the exact bigint in a counterexample as well.
function probe(js) {
  const code = instrument(js);
  if (code.split("return result === ").length !== 4) throw Error("Missing assertion");
  return code.replaceAll("return result === ", "return ");
}

const dir = mkdtempSync(join(tmpdir(), "ts-verify-jsx-contracts-"));
try {
  mkdirSync(join(dir, "empty"));
  const paths = cases.map((row, i) => compile(dir, row, i, "render"));
  const modeled = runLean("JsxContractCases.lean", paths);
  const actual = [];
  for (const [i, stem] of paths.entries()) {
    const js = readFileSync(stem + ".js", "utf8") + exposed;
    writeFileSync(stem + ".mjs", js);
    writeFileSync(stem + "-trace.mjs", probe(js));
    const normal = await import(pathToFileURL(stem + ".mjs"));
    const traced = await import(pathToFileURL(stem + "-trace.mjs"));
    for (const name of names) {
      const render = name === "render";
      const post = name + "_ensures";
      const rows = inputs.map(x => {
        const arg = render ? x : { value: x };
        const answer = normal[name](arg);
        const ok = normal[post](arg, answer);
        traced.events.length = 0;
        const wanted = traced[post](arg, answer);
        if (typeof answer !== "bigint" || typeof wanted !== "bigint" || traced[name](arg) !== answer ||
            ok !== (answer === wanted) || !normal[post](arg, wanted) || normal[post](arg, wanted + 1n)) {
          throw Error("Unexpected execution or postcondition in " + name);
        }
        const calls = traced.events.filter(e => e.startsWith("call:"));
        return { x, answer, wanted, ok, calls };
      });
      const failure = [0n, 1n].map(arg => rows.find(r => r.x === arg)).find(r => !r.ok);
      const verdict = failure ? [name, failure.x, failure.answer, failure.wanted].join(",") : "proved";
      for (const { x, answer, wanted, ok, calls } of rows) {
        actual.push([i, name, x, answer, wanted, ok, verdict, ["calls", ...calls].join("|")].join(" "));
      }
    }
  }
  compare(actual, modeled, "JSX component and renderer contracts, witnesses and nested calls");
} finally {
  rmSync(dir, { recursive: true, force: true });
}
