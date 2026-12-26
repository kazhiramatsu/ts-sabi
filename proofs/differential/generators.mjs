import { mkdirSync, mkdtempSync, readFileSync, renameSync, rmSync, writeFileSync } from "node:fs";
import { tmpdir } from "node:os";
import { join } from "node:path";
import { pathToFileURL } from "node:url";
import { compare, compiler, run, runLean } from "./runner.mjs";

// Only run this fixture, even when the verifier is used on other files.
if (process.argv.length !== 2) throw Error("This check takes no arguments.");
const fixture = String.raw`export function* stream(x: bigint): Generator<bigint, bigint, bigint> {
    try {
        const sent = yield x;
        if (sent) {
            yield sent;
        }
        return x + 1n;
    } finally {
        yield -x;
    }
}
`;
if (readFileSync(new URL("../async/generator.ts", import.meta.url), "utf8") !== fixture) {
  throw Error("Unexpected generator fixture.");
}

const ref0 = Object.freeze({});
const ref1 = Object.freeze({});
const symbol = Symbol("sent");

function value(x) {
  if (typeof x === "bigint") return x + "n";
  if (x === undefined || x === null || typeof x === "boolean") return String(x);
  if (x === "") return "empty";
  if (x === ref0) return "ref0";
  if (x === ref1) return "ref1";
  if (x === symbol) return "sym";
  throw Error("Unexpected value or identity.");
}

function request(stream, method, arg) {
  let reply;
  try {
    reply = stream[method](arg);
  } catch (e) {
    return "t:" + value(e);
  }
  if (!Object.hasOwn(reply, "value") || !Object.hasOwn(reply, "done") || typeof reply.done !== "boolean") {
    throw Error("Invalid iterator result.");
  }
  return (reply.done ? "d:" : "y:") + value(reply.value);
}

function sequences(length) {
  if (length === 0) return [[]];
  const tails = sequences(length - 1);
  return ["next", "return", "throw"].flatMap(head => tails.map(tail => [head, ...tail]));
}

function runNode(stream) {
  const calls = sequences(5);
  const results = [];
  for (const x of [-7n, 0n, 2n ** 100n + 3n]) {
    for (const sent of [0n, -3n, undefined, false, ref0, null, "", symbol]) {
      const args = [91n, sent, ref1, -73n, undefined];
      for (const methods of calls) {
        const it = stream(x);
        const replies = methods.map((method, index) => request(it, method, args[index]));
        const label = methods.map(method => method[0]).join("");
        results.push([value(x), value(sent), label, replies.join(",")].join(" "));
      }
    }
  }
  return results;
}

const dir = mkdtempSync(join(tmpdir(), "ts-verify-generators-"));
try {
  const src = join(dir, "generator.ts");
  const entry = join(dir, "generator.mjs");
  const typeRoots = join(dir, "empty");
  mkdirSync(typeRoots);
  writeFileSync(src, fixture);
  run(compiler, ["--ignoreConfig", "--strict", "--noEmitOnError", "--target", "esnext",
    "--module", "esnext", "--moduleDetection", "force", "--noResolve", "--removeComments",
    "--typeRoots", typeRoots, "--outDir", dir, src]);
  renameSync(join(dir, "generator.js"), entry);
  const modeled = runLean("GeneratorCases.lean", [src, entry]);
  const { stream } = await import(pathToFileURL(entry));
  compare(runNode(stream), modeled, "generator histories of five calls");
} finally {
  rmSync(dir, { recursive: true, force: true });
}
