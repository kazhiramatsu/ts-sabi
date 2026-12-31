# KPIs

What a change to tsc-rs is measured by. The workflow
[`kpi`](../.github/workflows/kpi.yml) measures these numbers and judges them;
the definitions are constants in [`kpi.py`](../.github/ci/kpi.py), and this
page explains them.

| KPI | Goal | A change fails when |
| --- | --- | --- |
| **Output** | identical to the base, and to `tsgo` in the conformance cases | anything differs (workflows `ci` and `compare`) |
| **Time against the base** | no slowdown | a cell is 1 % slower on two machines, or all the projects are slower in one mode and setting, by 0.5 % on average |
| **Time against tsrs** | every cell won | a cell falls behind tsrs through a slowdown that two machines show |
| **Peak memory against the base** | no increase without a reason | a cell is 5 % higher on two machines, or one mode and setting is 2 % higher on average |
| **Peak memory against tsrs** | recorded | – |
| **Instructions, one thread** | recorded, on request | – |

A *cell* is one project in one mode and one setting: the eight projects of
[compare.yml](../.github/workflows/compare.yml), with `--noEmit` and with emit,
at the default settings, on one thread and under the fast preset. That makes
48 cells:

| | default settings | one thread | fast preset |
| --- | --- | --- | --- |
| tsc-rs, base and change | | `TSRS_WORKERS=1 TSRS_CHECKERS=1` | `TSRS_FAST=1` |
| tsrs | | `--singleThreaded` | `--fast` |
| `tsgo` (on request) | | not measured | not measured |

A cell is *won* when tsc-rs takes at least 1 % less time than tsrs, *lost* when
it takes at least 1 % more, and *tied* in between.

## How it is measured

1. The base, the change and tsrs are built from source with their release
   profiles, without PGO. A compiler built from the same inputs before comes
   from the cache.
2. Every project has a machine of its own. A round runs all the compilers in
   turn, one process at a time, in an order that rotates; the base runs twice,
   and what separates its two runs is the noise of that machine. There are 15
   rounds, or as many as fit into the time (at least 8), after one that does
   not count.
3. Times are compared within a round only, and a cell counts as its median. A
   cell that is at least 0.5 % slower than the base, by a margin that chance
   gives less than once in twenty, is measured again: on another machine and
   in up to 30 rounds. So is one with a 5 % higher peak.
4. The change fails only for what the second machine shows too, so that the
   noise of one machine fails nobody. A smaller slowdown that repeats is
   reported.

The machines are shared Linux runners with four threads. The numbers compare
runs on one machine; they do not compare with each other across runs, nor with
the records made on macOS in [performance.md](performance.md).

## When it runs

- **On a pull request** that changes the compiler or the measurement. The
  table is the summary of the run's `kpi` job. When a cost is worth it (more
  memory for more speed, say), the owner accepts it with the label
  `kpi-accepted`; run the failed job again after setting it.
- **After a merge** to `main`. The result is appended to the branch
  [`kpi`](https://github.com/kazhiramatsu/tsc-rs/tree/kpi), whose page shows
  the newest scoreboard against tsrs and the last thirty commits.
- **By hand**, for any two revisions:

  ```sh
  gh workflow run kpi.yml -f head=my-branch
  gh workflow run kpi.yml -f head=97672d6b4 -f base=97672d6b4^1   # a change already in main
  ```

  `-f project=vscode` measures one project, `-f rounds=30` repeats more often,
  `-f tsgo=true` adds `tsgo`, `-f instructions=true` counts the instructions on
  one thread with Cachegrind, and `-f tsrs=v7.1.1` takes another version of
  tsrs.

Every single run is in the `measurement-…` and `again-…` artifacts;
`details.md` in the artifact `kpi` has the CPU times, the noise and the number
of rounds behind every cell.
