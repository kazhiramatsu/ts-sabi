# ts-sabi

A Rust port of the TypeScript compiler, called ts-sabi until January 2027 (the
records under `docs/design` keep that name; the variables `TS_SABI_*` are now
`TS_SABI_*`). The reference is TypeScript 7.1 (`tsgo`) at the commit vendored
in `vendor/typescript-native/<profile>`;
`scripts/typescript7.py` builds it when you need its exact behavior. The tsc
6.0.3 line is frozen at tag `v0.1.0`, and `main` keeps no 6.0.3 behavior.

Recent work and its records: the
[tsrs comparison packet](docs/design/greenfield/slices/ts71-perf-tsrs/README.md)
(started 2026-11-01, closed 11-06 and reopened for prototype/structure review
on 11-07; the current outcome is its first section, the prototypes are listed in
[PROTOTYPES.md](docs/design/greenfield/slices/ts71-perf-tsrs/PROTOTYPES.md));
before it,
the [real-project differences packet](docs/design/greenfield/slices/ts71-real-projects/README.md)
(the 2026-10-16 handover; LSP performance in
[ts71-perf-lsp](docs/design/greenfield/slices/ts71-perf-lsp/README.md)).
Developer setup and CI: [docs/setup.md](docs/setup.md). Keep the README a
short user guide.

## Rules

- Match `tsgo` by changing the existing code path; do not add parallel
  variants, mode flags or compatibility shims.
- Pin new behavior with unit tests against `tsgo`'s output, and check the
  affected conformance cases
  (`target/release/conformance-ts71 --case <suite>/<path>.ts --no-report --dump <dir>`
  where a local run is allowed; the hosted conformance job otherwise).
- Checks run on GitHub Actions, not on the owner's machine (owner's decision
  2026-12-30): push the branch, open the PR and read its runs. `ci` holds the
  workspace tests, Clippy, the one-checker conformance run and the suites.
  `compare` builds the PR's base and head and compares them: diagnostics,
  emitted files and syntax fingerprints on the eight projects (one thread,
  four, the default settings and the preset), the fingerprints of the vendored
  cases, and the four-checker conformance control with its known four
  differing configurations. Both must pass. Time, peak memory and
  instructions are measured there too (owner's decision 2026-12-31), by hand
  with `measure` ([docs/setup.md](docs/setup.md#github-actions)): it runs the
  base twice a round, and a difference it does not resolve stays open. Cycles
  and small wall-time differences need the owner's machine, and that needs the
  owner's word first. Change `ratchets/ts71/` only with `--update` at the
  final bytes.
- Keep the machine's load low: one heavy job at a time, `nice -n 20`,
  `cargo -j 2`, one or two workers. Keep wall-time measurements in dedicated
  windows without concurrent builds or tests.
- Inspect each check's real exit status (do not pipe it through `tail` or
  `grep`), and report only checks actually run, with their source identity.
- Performance work (making the compiler faster or lighter, comparing against
  `tsrs`/`tsgo`, running or measuring perf lanes) follows the project skill
  `measured-port-optimization`
  ([SKILL.md](.claude/skills/measured-port-optimization/SKILL.md)) and uses
  the tools in `scripts/perf/`: outputs byte-identical is the law, the
  `--extendedDiagnostics` work counters are recorded (not gated), and a
  candidate is judged on time and peak memory (owner's decision 2026-11-14):
  wall at the default settings and at one thread, cycles at one thread and
  peak footprint, with its own release binary on the common base and the
  base measured twice in the same window. Retired instructions at one thread
  (9 rounds, low mode, `scripts/perf/lowmode.py`) are the ledger for finding
  work and for deltas that wall cannot resolve, not the verdict: an
  instruction increase that does not make the compiler slower is acceptable,
  and an instruction decrease that costs time is not a gain.
  A question about a gap to another compiler starts from the skill's account
  of the whole gap (every sample of both ports on a common list of names,
  the differences summing to the gap) before any single cause is tested, and
  a prototype, census or lane is started only with a row of that account
  that bounds its gain (owner's decision 2026-11-21).

## Merging

- Work on a short-lived branch and open a PR whose body records the
  commands, source identity, results and remaining bounded differences.
- When the hosted `gates`, `compare` and `kpi` checks pass, merge without
  asking: `gh pr merge --merge --delete-branch` (merge commit only, never
  squash or rebase). Then record the hosted run and the merge in the owning
  packet on `main`.
- `kpi` ([docs/kpi.md](docs/kpi.md)) is required since 2027-01-01 (owner's
  decision). When a change cannot meet a limit after its cause was looked for,
  ask the owner with the numbers; the label `kpi-accepted` is set only on the
  owner's word.
- Markdown-only changes may land directly on `main` after `git diff --check`
  and a check of the changed links.
