import { mkdirSync, mkdtempSync, readFileSync, renameSync, rmSync, writeFileSync } from "node:fs";
import { tmpdir } from "node:os";
import { join } from "node:path";
import { pathToFileURL } from "node:url";
import { compare, compiler, run, runLean } from "./runner.mjs";

// The selected programs terminate on all tested inputs. Never import
// modules supplied as arguments or read unchecked source from disk.
if (process.argv.length !== 2) throw Error("This check takes no arguments.");
const bodies = [
  "let i=x; while (i<0n) { ++i; } return i;",
  "let i=x; while (i>0n) { i = i - 2n; } return i;",
  "let i=x; while (i>=0n) { i -= 3n; } return i;",
  "let i=x; while (i<=0n) { i += 3n; } return i;",
  "let i=x; while (i!==0n) { if (i>0n) i--; else i++; } return i;",
  "let i=0n; for (; i<x; i++) { if (i===3n) break; continue; } return i;",
  "let i=0n; outer: for (; i<x; ++i) { if (i===3n) break outer; continue outer; } return i;",
  "let n=0n; for (let i=x; i>0n; --i) { if (i===5n) continue; n += i; } return n;",
  "let n=1n; for (let i=x; i>0n; i--) { n *= i; } return n;",
  "let i=x; for (; i<0n;) { i += 2n; } return i;",
  "let i=x; do { i--; } while (i>4n); return i;",
  "let i=x; a: do { i++; if (i < -4n) continue a; i += x * x; } while (i<0n); return i;",
  "let i=x; do { if (i>0n) return i; break; } while (true); return -i;",
  "let i=x; a: while (i>0n) { try { continue a; } finally { --i; } } return i;",
  "let i=x; do { try { return i; } finally { i *= 3n; } } while (true); return i;",
  "let i=x; while (true) { try { return i; } finally { i *= 3n; break; } } return i;",
  "let i=x; while (true) { try { throw i; } finally { return i + 1n; } } return i;",
  "let i=x; while (i<0n) { try { break; } finally { throw i; } } return i;",
  "let i=x; a: for (; i<4n; i++) { try { break a; } finally { continue a; } } return i;",
  "let i=x; while (i>0n) { if (i>4n) { i = i - 4n; } else { i -= 1n; } } return i;",
  "let i=x; let n=i*2n; while (i>0n && n<40n) { n++; --i; } return i * n;",
  "let i=1n; while (i===1n) { i = x*x + 2n; } return i;",
  "let i=x; a: while (true) { try { try { return i; } finally { i--; break a; } } finally { ++i; } } return i;",
  "let i=x; while (i!==0n) { if (i<-4n) throw i; else return -i; } return 1n;",
  "switch (x) { default: return 1n; case 0n: return 0n; case 2n: return -2n; }",
  "switch (x) { case -1n: return -1n; default: return x; }",
  "switch (x) { case 2n: return -x; } return x;",
  "switch (x) {} return x;",
  "let i=x; switch (i) { case 1n: i=2n; case 8n: i+=4n; break; case 1n: i=0n; } return i;",
  "let i=x; switch (i) { default: i+=1n; case 2n: i*=2n; break; } return i;",
  "let i=x; switch (i) { case 0n: break; case 1n: switch(i){default: i+=2n; break;} i*=3n; break; default: i--; } return i;",
  "let i=x; switch (x*x) { case 9n: case 16n: case 25n: i=1n; break; default: i=0n; } return i;",
  "let i=x; switch (i) { case 0n: i++; case i: i*=3n; default: i--; } return i;",
  "let i=x; switch (i+1n) { case 0n: i*=2n; default: i+=3n; case 1n: case 6n: i+=4n; } return i;",
  "let i=x; a: while(i<2n) { switch(i){case -2n: break a; case 0n: ++i; continue; default: break;} i++; } return i;",
  "let i=x; a: for(;i<3n;++i) { switch(i){case 0n: continue a; case 1n: break; default: i+=1n;} i+=2n; } return i;",
  "let i=x; try { throw x; } catch { i+=2n; } finally { i*=3n; } return i;",
  "let i=x; try { if(x<0n) throw x; return i; } catch (e) { if(e===x) i=-i; else throw e; } finally { i++; } return i;",
  "let i=x; try { return i; } catch { return 2n; } finally { if(i===3n) throw -i; }",
  "let i=x; try { throw i; } catch (a) { try { throw x; } catch (b) { if (a===b) return i; throw b; } }",
  "try { throw x; } catch (err) { throw err; } finally { if (x > 0n) return x + 1n; }",
  "try { throw x; } catch (e) { throw e; } finally { throw -x; }",
  "try { throw x; } catch (e) { if (e === x) return e; throw 1n; }",
  "try { return x; } finally { try { throw 4n; } catch { return 5n; } }",
  "let i=x; while (i>0n) { try { throw i; } catch (err) { continue; } finally { --i; } } return i;",
  "let i=x; a: do { try { if(i<0n) throw i; break a; } catch { i++; continue a; } finally { i++; } } while(i<0n); return i;",
  "let i=x; a: while(true) { switch (i) { case 1n: try { throw x; } catch { break a; } finally { ++i; } default: break; } i++; break; } return i;",
  "let i=x; try { switch(i) { case 0n: throw i; case 1n: break; default: return i; } } catch { i++; } finally { i+=2n; } return i;",
  "let i=x; while(i<0n){ try { throw i; } catch { i++; } finally { if (i===-1n) return -i; } } return i;",
  "let i=0n; try { throw x; } catch (e) { if (e===x) i=x; } try { throw -x; } catch (e) { if (e===-x) i++; } return i;",
];
const fixtures = [
  ["for", String.raw`export function bounded(x: bigint): bigint {
    let total = 0n;
    outer: for (let i = 0n; i < x; ++i) {
        if (i === 5n) break outer;
        if (i === 0n) continue outer;
        total += 2n;
    }
    return total;
}

function bounded_ensures(x: bigint, result: bigint): boolean {
    return x <= 1n ? result === 0n : (x >= 5n ? result === 8n : result === 2n * (x - 1n));
}

function bounded_invariant(x: bigint, total: bigint, i: bigint): boolean {
    return i >= 0n && i <= 5n && (i === 0n || i <= x) && (i === 0n ? total === 0n : total === 2n * (i - 1n));
}
`],
  ["while", String.raw`export function scale(x: bigint): bigint {
    let i: bigint = x;
    let total = 0n;
    while (i > 0n) {
        i--;
        total += 3n;
    }
    return total;
}

function scale_ensures(x: bigint, result: bigint): boolean {
    return x > 0n ? result === 3n * x : result === 0n;
}

function scale_invariant(x: bigint, i: bigint, total: bigint): boolean {
    return x > 0n ? i >= 0n && total === 3n * (x - i) : i === x && total === 0n;
}
`],
  ["doWhile", String.raw`export function atLeastOne(x: bigint): bigint {
    let i = x;
    do {
        ++i;
    } while (i < 1n);
    return i;
}

function atLeastOne_ensures(x: bigint, result: bigint): boolean {
    return x < 0n ? result === 1n : result === x + 1n;
}

function atLeastOne_invariant(x: bigint, i: bigint): boolean {
    return x < 0n ? i <= 1n : i === x + 1n;
}
`],
  ["loopFault", String.raw`export function misplaced(x: bigint): bigint {
    let i = 0n;
    while (i < x) {
        if (i === 2n) break;
        i += 1n;
    }
    return i;
}

function misplaced_ensures(x: bigint, result: bigint): boolean {
    return x <= 0n ? result === 0n : result === x;
}
`],
  ["switch", String.raw`export function dispatch(x: bigint): bigint {
    let y = 0n;
    switch (x) {
        case 0n:
            y = 2n;
        default:
            y += 3n;
        case 1n:
            y += 5n;
            break;
        case 2n:
            y = 7n;
    }
    return y;
}

function dispatch_ensures(x: bigint, result: bigint): boolean {
    return x === 0n ? result === 10n : (x === 1n ? result === 5n : (x === 2n ? result === 7n : result === 8n));
}
`],
  ["catchFinally", String.raw`export function recover(x: bigint): bigint {
    let total = x;
    try {
        if (x < 0n) throw x;
        return total;
    } catch (error) {
        if (error === x) total = -total;
        else throw error;
    } finally {
        total++;
        if (x === 0n) return total;
    }
    return total;
}

function recover_ensures(x: bigint, result: bigint): boolean {
    return x > 0n ? result === x : result === 1n - x;
}
`],
  ["switchLoop", String.raw`export function stopAtThree(x: bigint): bigint {
    let i = 0n;
    outer: for (; i < x; i++) {
        switch (i) {
            case 0n:
                continue outer;
            default:
                break;
            case 3n:
                break outer;
        }
        i++;
    }
    return i;
}

function stopAtThree_ensures(x: bigint, result: bigint): boolean {
    return x <= 0n ? result === 0n : (x === 1n ? result === 1n : result === 3n);
}

function stopAtThree_invariant(x: bigint, i: bigint): boolean {
    return i === 0n || (i === 1n && x >= 1n) || (i === 3n && x >= 2n);
}
`],
  ["throwFault", String.raw`export function checked(x: bigint): bigint {
    try {
        if (x < 0n) throw x;
        return x;
    } finally {
        if (x === -1n) throw 7n;
    }
}

function checked_ensures(x: bigint, result: bigint): boolean {
    return result === x;
}
`],
];

const dir = mkdtempSync(join(tmpdir(), "ts-verify-loops-"));
try {
  const typeRoots = join(dir, "empty");
  mkdirSync(typeRoots);
  const modules = fixtures.map(([name, source]) => {
    if (readFileSync(new URL("../control/" + name + ".ts", import.meta.url), "utf8") !== source) {
      throw Error("Unexpected loop fixture " + name);
    }
    const stem = join(dir, name);
    writeFileSync(stem + ".ts", source);
    return stem;
  });
  for (const [i, body] of bodies.entries()) {
    const stem = join(dir, "case" + i);
    writeFileSync(stem + ".ts", "export function f(x: bigint): bigint {" + body +
      "} function f_ensures(x: bigint, r: bigint): boolean { return true; }");
    modules.push(stem);
  }
  run(compiler, ["--ignoreConfig", "--strict", "--noEmitOnError", "--target", "esnext",
    "--module", "esnext", "--moduleDetection", "force", "--noResolve", "--removeComments",
    "--typeRoots", typeRoots, "--outDir", dir, ...modules.map(stem => stem + ".ts")]);
  for (const stem of modules) renameSync(stem + ".js", stem + ".mjs");

  const modeled = runLean("LoopCases.lean", modules);
  const actual = [];
  for (const stem of modules) {
    const exports = Object.values(await import(pathToFileURL(stem + ".mjs")));
    if (exports.length !== 1) throw Error("Expected one exported function.");
    for (let x = -32n; x <= 32n; x++) {
      let value;
      let outcome;
      try {
        value = exports[0](x);
        outcome = "return";
      } catch (e) {
        value = e;
        outcome = "throw";
      }
      if (typeof value !== "bigint") throw Error("Expected a bigint payload.");
      actual.push([stem, x, outcome, value].join(" "));
    }
  }
  compare(actual, modeled, "compiled control-flow cases");
} finally {
  rmSync(dir, { recursive: true, force: true });
}
