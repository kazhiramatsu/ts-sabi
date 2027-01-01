# KPIs

What a change to ts-sabi is measured by. The workflow
[`kpi`](../.github/workflows/kpi.yml) measures these numbers and judges them;
the limits are constants in [`kpi.py`](../.github/ci/kpi.py), the measurements
are [`measure.py`](../.github/ci/measure.py) (the compiler) and
[`editor.py`](../.github/ci/editor.py) (the language server), and this page
explains them.

| KPI | Goal | A change fails when |
| --- | --- | --- |
| **Output** | identical to the base, and to `tsgo` in the conformance cases | anything differs (workflows `ci` and `compare`) |
| **Compiler: time against the base** | no slowdown | a cell is 1 % slower on two machines, or all the projects are slower in one mode and setting, by 0.5 % on average |
| **Compiler: time against tsrs** | every cell won | a cell falls behind tsrs through a slowdown that two machines show |
| **Compiler: peak memory against the base** | no increase without a reason | a cell is 5 % higher on two machines, or one mode and setting is 2 % higher on average |
| **Editor: time against the base** | no slowdown | the same with 5 % and 2.5 % |
| **Editor: time against tsrs** | every cell won | the same as for the compiler |
| **Editor: peak memory against the base** | no increase without a reason | the same with 10 % and 5 % |
| **Editor: answers** | the base's | the language server answers a question differently on two machines |
| **Peak memory against tsrs** | recorded | – |
| **Compiler: instructions, one thread** | recorded, on request | – |

A *cell* is one project in one mode and one setting. The projects are the eight
of [compare.yml](../.github/workflows/compare.yml).

**Compiler**, 48 cells: with `--noEmit` and with emit, each

| | default settings | one thread | fast preset |
| --- | --- | --- | --- |
| ts-sabi, base and change | | `TS_SABI_WORKERS=1 TS_SABI_CHECKERS=1` | `TS_SABI_FAST=1` |
| tsrs | | `--singleThreaded` | `--fast` |
| `tsgo` (on request) | | not measured | not measured |

**Editor**, 32 cells: one session with the language server gives four of them.

| Cell | What the user waits for |
| --- | --- |
| opening | from the server's start to the diagnostics of the first file |
| typing | after a character: the completions, then the diagnostics, then a hover elsewhere (the sum of the three medians of 24 keystrokes) |
| all at once | after a character: the six requests an editor sends together, until all are answered (the median) |
| browsing | 24 files across the project: diagnostics, symbols, tokens, folding, formatting, hovers, definitions, highlights, references, completions, signatures and workspace symbols (the geometric mean over these kinds of their mean times, so that every kind counts alike) |

A cell is *won* when ts-sabi takes less time than tsrs by at least 1 % (editor:
3 %), *lost* when it takes as much more, and *tied* in between. The peak of an
editor cell is the server's largest resident set until then.

## How it is measured

1. The base, the change and tsrs are built from source with their release
   profiles, without PGO. A compiler built from the same inputs before comes
   from the cache.
2. Every project has a machine of its own for the compiler and one for the
   editor. A round runs all the compilers in turn, one process at a time, in
   an order that rotates; the base runs twice, and what separates its two runs
   is the noise of that machine. There are 15 rounds (editor: 10), or as many
   as fit into the time (at least 8; editor: 5), after one that does not count.
3. Every round runs new copies of the compilers. Where the file of a compiler
   lies in memory makes it up to 3 % faster or slower for as long as the file
   is there, so that the same compiler built twice looked like a change. With
   new copies this is noise between the rounds, like the rest.
4. Times are compared within a round only, and a cell counts as its median. A
   cell that is at least 0.5 % slower than the base (editor: 3 %), by a margin
   that chance gives less than once in twenty, is measured again: on another
   machine and in up to 30 rounds (editor: 20). So is one with a 5 % higher
   peak (editor: 10 %), and an editor session with another answer.
5. The change fails only for what the second machine shows too, so that the
   noise of one machine fails nobody. A smaller slowdown that repeats is
   reported.

The limits of the editor are wider because a session is a few hundred short
requests: medians of the same server differ by up to 4 % in time and 12 % in
peak memory. An answer that the base itself gives in two ways is not compared.

The machines are shared Linux runners with four threads. The numbers compare
runs on one machine; they do not compare with each other across runs, nor with
the records made on macOS in [performance.md](performance.md).

## When it runs

- **On a pull request** that changes the compiler or the measurement. The
  table is the summary of the run's `kpi` job. The check is required: a pull
  request that fails it cannot be merged. When a cost is worth it (more memory
  for more speed, say) or an answer changes on purpose, the owner accepts it
  with the label `kpi-accepted`; run the failed job again after setting it.
  Other pull requests pass it at once.
- **After a merge** to `main`. The result is appended to the branch
  [`kpi`](https://github.com/kazhiramatsu/ts-sabi/tree/kpi), whose page shows
  the newest scoreboard against tsrs and the last thirty commits.
- **By hand**, for any two revisions:

  ```sh
  gh workflow run kpi.yml -f head=my-branch
  gh workflow run kpi.yml -f head=97672d6b4 -f base=97672d6b4^1   # a change already in main
  ```

  `-f project=vscode` measures one project, `-f part=editor` only the language
  server (or `compiler`), `-f rounds=30` repeats more often,
  `-f tsgo=true` adds `tsgo`, `-f instructions=true` counts the instructions on
  one thread with Cachegrind, and `-f tsrs=v7.1.1` takes another version of
  tsrs.

Every single run is in the `measurement-…` and `again-…` artifacts;
`details.md` in the artifact `kpi` has the CPU times, the noise and the number
of rounds behind every cell, and the time of every kind of editor request.
