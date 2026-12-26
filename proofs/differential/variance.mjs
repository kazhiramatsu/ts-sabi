import { spawnSync } from "node:child_process";
import { mkdtempSync, rmSync, writeFileSync } from "node:fs";
import { tmpdir } from "node:os";
import { join } from "node:path";
import { compare, runLean, typeCompilers } from "./runner.mjs";

// Placeholders stand only for type references. The expanded structural
// checks contain no generic declaration or variance annotation.
const shapes = [
  "{ readonly item: @T }",
  "{ put: (value: @T) => void }",
  "{ read: () => @T; write: (value: @T) => void }",
  "{ readonly T: string }",
  "{ child: { readonly convert: (value: { box: @T }) => number } }",
  "{ on: (notify: (value: @T) => void) => void }",
  "{ next: (observer: (fn: (x: @T) => void) => void) => void }",
  "(arg: @T) => void",
  "(arg: string) => @T",
  "(T: string) => bigint",
  "(T: @T) => @T",
  "(x: number, relay: (value: @T) => void) => { result: @T }",
  "(x: { cb: () => @T }) => number",
  "() => (value: @T) => boolean",
  "{ put(value: @T): void }",
  "{ roundtrip(value: @T): @T }",
  "{ write(value: @T): void; read: () => @T }",
  "{ put(value: @T): void; write: (x: @T) => void }",
  "{ listen(callback: (x: @T) => void): void }",
  "{ listen(callback: (x: @T) => @T): void }",
  "{ from(callback: () => @T): void }",
  "{ twice(callback: (f: (value: @T) => void) => number): void }",
  "{ nested: { push(value: @T): void } }"
];
const rows = [];
for (const body of shapes) {
  for (const marker of ["in", "out", "in out"]) {
    rows.push({ params: [[marker, "T"]], body, iface: body.startsWith("{") && rows.length % 2 === 0 });
  }
}
for (const [first, second] of [["in", "out"], ["out", "out"], ["in", "in"], ["in out", "in out"]]) {
  const params = [[first, "A"], [second, "B"]];
  rows.push({ params, body: "(x: @A) => @B" });
  rows.push({ params, body: "{ both(a: @A, b: @B): void }", iface: true });
  rows.push({ params, body: "{ accept: (value: { input: @A }) => { output: @B }; on: (f: (x: @B) => void) => void }", iface: true });
}

for (const marker of ["in", "out", "in out"]) {
  rows.push({ params: [[marker, "T"], ["fixed", "Cache"]], body: "{ push(value: @T): @Cache; lookup: (key: @Cache) => @T }" });
  rows.push({ params: [["fixed", "Cache"], [marker, "T"]], body: "{ put(cache: @Cache, value: @T): void; store: (value: @T) => @Cache }", iface: true });
}

const declarations = [];
const checks = [];
const observations = [];
for (const [index, { params, body, iface }] of rows.entries()) {
  const name = "Shape" + index;
  const header = params.map(([mode, key]) => mode === "fixed" ? key : mode + " " + key).join(", ");
  const generic = body.replaceAll("@", "");
  const line = iface ? `export interface ${name}<${header}> ${generic}` : `export type ${name}<${header}> = ${generic};`;
  const members = [];
  for (const [mode, key] of params) {
    const offset = line.indexOf(mode + " " + key, line.indexOf("<")) + 1;
    const item = { name, mode, key, offset };
    members.push(item);
    observations.push(item);
    const narrow = body.replace(/@\w+/g, "string");
    const wide = body.replace(/@(\w+)/g, (_, token) => token === key ? "(string | number)" : "string");
    const unrelated = body.replace(/@(\w+)/g, (_, token) => token === key ? "number" : "string");
    const others = body.replace(/@(\w+)/g, (_, token) => token === key ? "string" : "(string | number)");
    const cross = params.length === 1 ? ["cross", unrelated, narrow] : ["cross", others, wide];
    for (const [direction, src, dst] of [
      ["forward", narrow, wide], ["reverse", wide, narrow],
      ["unrelated", narrow, unrelated], cross
    ]) {
      const id = checks.length;
      const text = `type S${id} = ${src}; type D${id} = ${dst}; declare const x${id}: S${id}; export const y${id}: D${id} = x${id};`;
      checks.push({ text, item, direction });
    }
  }
  declarations.push({ line, members });
}
const input = declarations.map(row => row.line).join("\n") + "\n";
const root = mkdtempSync(join(tmpdir(), "ts-variance-"));
try {
  // The compiler checks these fixed strings only. No JavaScript is emitted.
  writeFileSync(join(root, "variance.ts"), input + checks.map(check => check.text).join("\n") + "\n");
  function observe(binary) {
    for (const item of observations) {
      Object.assign(item, { issue: "ok", forward: true, reverse: true, unrelated: true, cross: true });
    }
    const result = spawnSync(binary, [
      "--ignoreConfig", "--strict", "--skipLibCheck", "--noEmit", "--target", "esnext",
      "--module", "esnext", "--moduleDetection", "force", "--noResolve", "--pretty", "false",
      "--typeRoots", join(root, "empty"), "variance.ts"
    ], { cwd: root, encoding: "utf8", env: { ...process.env, RAYON_NUM_THREADS: "1", GOMAXPROCS: "1" } });
    if (result.error || result.signal || ![1, 2].includes(result.status)) throw Error(String(result.error || result.signal || result.stdout));
    const output = result.stdout + result.stderr;
    let seen = 0;
    for (const line of output.trimEnd().split(/\r?\n/)) {
      if (/^\s/.test(line) && !/\berror TS\d+:/.test(line) && seen) continue; // continued text of the diagnostic
      const match = /^variance\.ts\((\d+),(\d+)\): error TS(\d+):/.exec(line);
      if (!match) throw Error(line);
      const [, rawLine, rawColumn, code] = match;
      const index = Number(rawLine) - 1;
      if (code === "2636" && index < declarations.length) {
        const item = declarations[index].members.find(m => m.offset === Number(rawColumn));
        if (!item || !["in", "out"].includes(item.mode) || item.issue !== "ok") throw Error(line);
        item.issue = item.mode === "out" ? "forward" : "reverse";
      } else if (code === "2322" && index >= declarations.length) {
        const check = checks[index - declarations.length];
        if (!check || !check.item[check.direction]) throw Error(line);
        check.item[check.direction] = false;
      } else {
        throw Error(line);
      }
      seen++;
    }
    return observations.map(({ name, key, mode, issue, forward, reverse, unrelated, cross }) =>
      [name, key, mode, issue, forward, reverse, unrelated, cross].join(" "));
  }
  const compilers = typeCompilers();
  const actual = observe(compilers[0][0]);
  for (const [binary, name] of compilers.slice(1)) {
    const other = observe(binary);
    const index = actual.findIndex((row, i) => other[i] !== row);
    if (index >= 0) throw Error(name + " " + other[index] + "\ntsc-rs " + actual[index]);
  }
  const names = compilers.map(([, name]) => name).join(" and ");
  compare(actual, runLean("VarianceCases.lean", [], input),
    "variance parameters and " + checks.length + " structural comparisons checked by " + names);
} finally {
  rmSync(root, { recursive: true, force: true });
}
