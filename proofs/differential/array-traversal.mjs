import { compare, runLean } from "./runner.mjs";

if (process.argv.length !== 2) throw Error("This check takes no arguments.");

function words(n) {
  if (!n) return [[]];
  const tail = words(n - 1);
  return [-1n, 0n, 1n].flatMap(v => tail.map(xs => [v, ...xs]));
}

const samples = [0, 1, 2, 3, 4].flatMap(words).concat([
  [2n ** 170n, -(2n ** 170n)], Array(7).fill(0n),
  [1n, 2n, 3n, 4n, 5n], [-1n, 2n, -3n, 4n, -5n, 6n],
]);

const methods = ["forEach", "map", "filter", "every", "some", "find", "findIndex", "findLast", "findLastIndex"];

function encode(x) {
  if (x === undefined) return "u";
  if (typeof x === "bigint") return "i" + x;
  if (typeof x === "number") return "n" + x;
  if (typeof x === "boolean") return String(x);
  throw Error("unexpected callback result");
}

function slots(a) {
  const items = Array.from({ length: a.length }, (_, i) => Object.hasOwn(a, i) ? encode(a[i]) : "-");
  return "[" + items.join(",") + "]";
}

function edit(a, i, x, mode) {
  switch (mode) {
    case 0: a[a.length] = 8n; break;
    case 1: delete a[i + 1]; break;
    case 2: a[i + 1] = 9n; break;
    case 3: a.length = 1; a[5] = undefined; break;
    case 4: delete a[i]; break;
    case 5: delete a[i]; a[i + 1] = x; break;
    case 6:
      if (Object.hasOwn(a, 1)) Object.defineProperty(a, "1", { configurable: false });
      a.length = 0;
      break;
    case 7: a[0] = 6n; a.length = NaN; break;
    case 8: a[2] = undefined; delete a[0]; break;
    case 9: a.length = i; a[1] = 10n; break;
  }
}

// Preserve the actual order of calls, the item and length observed on
// entry, the final receiver (including holes), and result or exception.
function trial(xs, hole, method, mode) {
  const a = [...xs];
  if (hole) delete a[1];
  const calls = [];
  const events = [];
  let result;
  try {
    result = a[method]((x, i, source) => {
      if (source !== a) throw Error("callback identity");
      calls.push(i);
      events.push(i + "=" + encode(x) + "/" + a.length);
      edit(a, i, x, mode);
      return [1n, x, x === undefined, i % 2 === 1][mode % 4];
    });
    result = Array.isArray(result) ? slots(result) : encode(result);
  } catch (e) {
    if (!(e instanceof TypeError || e instanceof RangeError)) throw e;
    result = e.name;
  }
  return [calls.join(",") + "|" + events.join(","), slots(a), result].join(" ");
}

const actual = [];
for (const [j, xs] of samples.entries()) {
  for (const hole of [false, true]) {
    for (const [k, method] of methods.entries()) {
      for (let mode = 0; mode < 10; mode++) {
        actual.push([j, hole, k, mode, trial(xs, hole, method, mode)].join(" "));
      }
    }
  }
}

compare(actual, runLean("ArrayTraversalCases.lean"), "mutating array callback cases");
