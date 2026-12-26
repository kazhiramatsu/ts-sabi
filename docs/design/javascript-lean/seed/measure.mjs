// Inputs, inventory and observations are pinned independently of Lean output.
// No file from a caller is evaluated as JavaScript.
const goals = ["sound", "complete", "deterministic", "guarded_all", "eager_at_zero", "eager_wrong", "short_circuit", "and_bridge"];
const samples = [-9007199254740993n, -43n, -7n, -5n, -1n, 0n, 1n, 5n, 7n, 43n, 9007199254740993n];
const programs = {
  guarded: x => x && (42n / x),
  eager: x => 42n / x,
};

function observe(f, x) {
  try {
    const value = f(x);
    if (typeof value !== "bigint") throw new TypeError("Expected BigInt");
    return "return:" + value.toString();
  } catch (error) {
    if (error instanceof RangeError) return "throw:RangeError";
    throw error;
  }
}

function traceRows() {
  const rows = [];
  const inputs = [[0n, 7n], [-3n, 7n], [0n, null], [-3n, null], [null, 7n]];
  for (const op of ["and", "or"]) {
    for (const [i, [l, r]] of inputs.entries()) {
      let log = "";
      const read = (side, v) => {
        log += side;
        if (v === null) throw new RangeError();
        return v;
      };
      const result = observe(() => op === "and"
        ? read("L", l) && read("R", r)
        : read("L", l) || read("R", r));
      rows.push(["trace " + op + " " + i, log + " " + result]);
    }
  }
  return rows;
}

export function expectedRows() {
  return samples.flatMap(x => Object.entries(programs).map(([name, f]) =>
    ["obs " + name + " " + x, observe(f, x)])).concat([
      ["obs andFail 0", observe(x => (42n / x) && x, 0n)],
      ["obs leftFail 0", observe(x => (42n / x) / 1n, 0n)],
      ["obs rightFail 0", observe(x => 1n / (42n / x), 0n)],
    ], traceRows());
}

// Fail closed on a missing, duplicate, additional or malformed record.
// The kernel checks the statements in Check.lean. This is a CI check for a
// reviewed checkout, not a checker for untrusted Lean code or proof text.
export function measure(transcript) {
  const remaining = new Set(goals);
  const expected = new Map(expectedRows());
  const used = new Set();
  const differences = [];
  let matches = 0;
  for (const line of transcript.trimEnd().split(/\r?\n/)) {
    const audit = /^'Gates\.(\w+)' (?:does not depend on any axioms|depends on axioms: \[([^\]]+)\])$/.exec(line);
    if (audit) {
      if (!remaining.delete(audit[1])) throw new Error("Unexpected theorem " + audit[1]);
      for (const axiom of audit[2]?.split(", ") ?? []) {
        if (axiom !== "propext") throw new Error("Unexpected axiom " + axiom);
        used.add(axiom);
      }
      continue;
    }
    const row = /^(obs \w+ -?\d+) (return:-?\d+|throw:RangeError)$/.exec(line) ??
      /^(trace \w+ \d+) (LR? (?:return:-?\d+|throw:RangeError))$/.exec(line);
    if (!row || !expected.has(row[1])) throw new Error("Unexpected observation " + line);
    const node = expected.get(row[1]);
    expected.delete(row[1]);
    if (row[2] === node) matches++;
    else differences.push({ id: row[1], node, lean: row[2] });
  }
  if (remaining.size || expected.size) throw new Error("Incomplete proof or observation inventory");
  return {
    ok: differences.length === 0,
    theorems: goals.map(name => "Gates." + name),
    axioms: [...used].sort(),
    claims: [
      { id: "guarded", verdict: "proved", theorem: "Gates.guarded_all" },
      { id: "eager", verdict: "refuted", theorem: "Gates.eager_wrong",
        witness: { input: "0n", outcome: "throw:RangeError", theorem: "Gates.eager_at_zero" } },
    ],
    differential: { total: matches + differences.length, matches, differences },
  };
}
