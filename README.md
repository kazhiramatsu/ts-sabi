# ts-sabi

## What is ts-sabi?

A TypeScript compiler written in Rust (*sabi*, さび, is Japanese for "rust").
It does what `tsc` of TypeScript 7.1 does (the native compiler, `tsgo`), with
the same `tsconfig.json`, the same command line and the same output, in
[about a third of the time and memory](#performance).

It type-checks, writes JavaScript, declaration files and source maps, watches,
builds project references and serves editors, all from one executable that does
not need Node.js.

## Why ts-sabi?

- **`tsgo` is the specification.** Diagnostics and output files are to be the
  same byte for byte. There is no dialect, no extra rule and no stricter mode;
  a difference is a bug.
- **Faster by doing the work cheaper, not by leaving it out.** No check is
  skipped for speed. A speed-up that could change an answer stays behind a
  switch that is off by default.
- **The same answer every time.** By default, which checker thread gets a file
  follows from the program alone, never from timing.
- **Every change is verified.** A change to the compiler is merged only after
  TypeScript's own test suite passed, its output on eight real projects was
  compared with the previous build's, and its time and memory were held to
  [fixed limits](docs/kpi.md).

## Quick Start

You need macOS or Linux, [Rust (rustup)](https://www.rust-lang.org/tools/install),
Git and a native linker (on macOS, the Xcode Command Line Tools). There are no
prebuilt binaries for TypeScript 7.1 yet.

```sh
git clone https://github.com/kazhiramatsu/ts-sabi.git && cd ts-sabi
cargo install --locked --path crates/cli   # builds for some minutes, installs into ~/.cargo/bin
ts-sabi --noEmit -p examples/type-check     # check the example project
```

The example contains one mistake:

```text
examples/type-check/main.ts:1:7 - error TS2322: Type 'string' is not assignable to type 'number'.

1 const count: number = "three";
        ~~~~~


Found 1 error in examples/type-check/main.ts:1
```

Then run it in a project of your own, with its dependencies installed:

```sh
ts-sabi --noEmit -p .
```

## Examples

**In `package.json`.** Write `ts-sabi` where the scripts say `tsc`:

```json
{ "scripts": { "build": "ts-sabi -p .", "typecheck": "ts-sabi --noEmit -p ." } }
```

**While you work, and in a monorepo:**

```sh
ts-sabi --noEmit --watch -p .   # check again on every change
ts-sabi -b                      # build the project and the projects it references
```

**On a machine with many cores,** let the check use more of them:

```sh
TS_SABI_FAST=1 ts-sabi --noEmit -p .
```

**With Astro or Vue files,** list the npm package that turns them into
TypeScript (a content mapper) in `tsconfig.json`, and allow ts-sabi to start it:

```json
{ "contentMappers": [{ "package": "@astrojs/ts-content-mapper", "extensions": [".astro"] }] }
```

```sh
ts-sabi --runExternalCode --noEmit -p .
```

**From a Rust program,** without starting another process:

```toml
[dependencies]
tsc-compiler = { package = "ts-sabi-compiler", git = "https://github.com/kazhiramatsu/ts-sabi" }
```

```rust
fn main() {
    let arguments = ["--noEmit", "-p", "."].map(String::from);
    let output = tsc_compiler::run_cli(&arguments);
    print!("{}", output.stdout());
    std::process::exit(output.exit_code());
}
```

More options: [Usage](docs/usage.md).

## What it adds to tsc

- **A compiler you can build into a Rust program.** The crates load, check and
  compile a project in your process and return diagnostics as values and
  output files in memory. The file system, clock and environment can be your
  own, so a project need not exist on disk.
  [Rust API](docs/rust-api.md) (experimental)
- **A fast preset.** `TS_SABI_FAST=1` runs as many checkers as the machine and
  the program can use, keeps related files together and lets a checker that is
  done take work from the others.
  [How it works](docs/performance.md#the-fast-preset)
- **A check that learns the project.** With `TS_SABI_LANE_PROFILE=<file>` a run
  records what each file cost, and later runs level their checkers by it:
  6 to 17 % less time on six of the eight projects below, no gain on the other
  two, and the same diagnostics.
  [The lane profile](docs/performance.md#the-lane-profile)
- **Little `unsafe`.** The parser, binder, checker and emitter forbid it. It
  is kept in two storage crates and the command's start-up code.

## Performance

Type check (`--noEmit`) of eight open-source projects: wall-clock time and
peak memory at the default settings, median of 27 runs on an Apple M5 (4
performance and 6 efficiency cores, 32 GiB), November 28, 2026.

| Project | tsgo | tsrs | ts-sabi |
| --- | ---: | ---: | ---: |
| VS Code `src` | 4.43 s · 6,225 MiB | 1.86 s · 2,281 MiB | 1.67 s · 2,181 MiB |
| Next.js `packages/next` | 1.28 s · 1,510 MiB | 0.48 s · 576 MiB | 0.44 s · 478 MiB |
| zod | 0.86 s · 1,600 MiB | 0.31 s · 580 MiB | 0.25 s · 463 MiB |
| Effect `packages/effect` | 0.75 s · 1,080 MiB | 0.30 s · 432 MiB | 0.27 s · 382 MiB |
| Playwright | 0.55 s · 905 MiB | 0.20 s · 352 MiB | 0.19 s · 346 MiB |
| Vue | 0.52 s · 661 MiB | 0.19 s · 231 MiB | 0.18 s · 228 MiB |
| TypeScript `src/compiler` | 0.35 s · 367 MiB | 0.14 s · 139 MiB | 0.14 s · 154 MiB |
| hono | 0.16 s · 261 MiB | 0.06 s · 109 MiB | 0.05 s · 103 MiB |

ts-sabi printed exactly `tsgo`'s diagnostics on all eight.

With the opt-in modes that use more cores:

| Project | tsrs `--fast` | ts-sabi `TS_SABI_FAST=1` |
| --- | ---: | ---: |
| VS Code `src` | 1.07 s · 1,836 MiB | 1.12 s · 2,149 MiB |
| Next.js `packages/next` | 0.26 s · 560 MiB | 0.25 s · 623 MiB |
| zod | 0.19 s · 503 MiB | 0.19 s · 559 MiB |
| Effect `packages/effect` | 0.20 s · 388 MiB | 0.17 s · 420 MiB |
| Playwright | 0.14 s · 350 MiB | 0.13 s · 419 MiB |
| Vue | 0.12 s · 252 MiB | 0.11 s · 295 MiB |
| TypeScript `src/compiler` | 0.12 s · 137 MiB | 0.12 s · 158 MiB |
| hono | 0.04 s · 95 MiB | 0.05 s · 103 MiB |

- `tsgo` is TypeScript 7.1 at the commit ts-sabi follows (`aa814927`).
  [tsrs](https://github.com/oxc-project/tsrs), another port to Rust, is
  version 7.1.0-beta.tsrs3.
- Both Rust compilers are plain release builds, without profile-guided
  optimization (PGO). The binaries tsrs publishes are PGO builds.
- On Linux ts-sabi is faster than tsrs on all eight as well, by 7 to 20 %, and
  by 5 to 22 % when it writes the output files. It needs more memory on seven
  of them for the type check, up to 2.3 times as much (default settings,
  [GitHub's hosted machines](https://github.com/kazhiramatsu/ts-sabi/actions/runs/53047734157),
  January 1, 2027).

In an editor, the experimental language server on the same Linux machines: the
time from its start to the first file's diagnostics, and from a typed character
until the six requests an editor then sends are answered (medians of 10
sessions).

| Project | Opening: tsrs | ts-sabi | Keystroke: tsrs | ts-sabi |
| --- | ---: | ---: | ---: | ---: |
| VS Code `src` | 1,139 ms | 1,083 ms | 34 ms | 26 ms |
| Next.js `packages/next` | 326 ms | 280 ms | 149 ms | 74 ms |
| zod | 126 ms | 112 ms | 78 ms | 51 ms |
| Effect `packages/effect` | 150 ms | 136 ms | 34 ms | 34 ms |
| Playwright | 174 ms | 161 ms | 16 ms | 16 ms |
| Vue | 200 ms | 172 ms | 99 ms | 84 ms |
| TypeScript `src/compiler` | 101 ms | 93 ms | 46 ms | 39 ms |
| hono | 63 ms | 48 ms | 7 ms | 6 ms |

Over a session it needs about as much memory as tsrs on VS Code and Next.js,
and 1.2 to 1.6 times as much on the others.

Method and more measurements: [docs/performance.md](docs/performance.md).

## Compatibility & Limitations

ts-sabi follows TypeScript 7.1 at commit `aa814927`, a development version.

| Compared with `tsgo` | Same |
| --- | --- |
| TypeScript's test suite, every configuration `tsgo`'s runner compares | 13,577 of 13,577 |
| DefinitelyTyped, diagnostics of each package | 9,067 of 9,067 |
| Emitted files of the eight projects above | 53,137 of 53,137 |
| Language server sessions of TypeScript's tests | 4,583 of 4,584 |

What to know before you use it:

- **Output can differ under `TS_SABI_FAST=1`.** A program whose diagnostics
  depend on the order of checking may print a few of them differently, also
  from run to run. The default does not have this.
- **The language server, the API server and the Rust API are experimental.**
  The language server has not been tried in editors yet.
- **TypeScript 7 removed options,** such as `baseUrl`, `outFile` and
  `target: "es5"`; they are errors here too. For TypeScript 6.0 there is
  [release v0.1.0](https://github.com/kazhiramatsu/ts-sabi/releases/tag/v0.1.0).
- **Windows is not supported yet.** ts-sabi does not build there.
- `-b` builds one project at a time.

The full account, with every known difference:
[docs/compatibility.md](docs/compatibility.md).

## How it works

A run has four phases, and each uses several threads:

| Phase | What happens |
| --- | --- |
| **Load** | Reads `tsconfig.json`, then parses the files and resolves their imports. The standard library is part of the executable. |
| **Bind** | Collects each file's declarations into symbols, while other files are still loading. |
| **Check** | Four checkers divide the files as `tsgo` divides them. Each has its own type tables. |
| **Emit** | Turns the files into JavaScript, declarations and source maps and writes them. |

Two decisions shape the data:

- **Compact records.** Syntax nodes, symbols and types are fixed-size records
  that never move and are named by 32-bit numbers. A node's address follows
  from its number, so reading it takes no lookup.
- **Memory in blocks.** Records are allocated in large blocks. A checker that
  has finished gives its blocks back whole, for another to use, instead of
  freeing its records one by one.

The code is a set of crates that follow the phases: `program` (load), `syntax`,
`binder`, `checker`, `emitter`, `compiler` (the driver), `ls` and `lsp` (the
language server), over `store` and `arena` (the records). The design documents
start at [docs/design](docs/design/README.md).

## Development & License

```sh
cargo build --release          # target/release/ts-sabi
cargo test -p ts-sabi-checker   # the tests of one crate
```

A pull request runs the workspace's tests, TypeScript's test suite, and the
comparison and the [measurement](docs/kpi.md) on the eight projects on GitHub
Actions. Requirements, the checks and how to run them:
[docs/setup.md](docs/setup.md).

ts-sabi is released under the [MIT license](LICENSE). The TypeScript files
under `vendor/`, among them the standard library declarations built into the
executable, are Microsoft's
([TypeScript](https://github.com/microsoft/TypeScript), Apache License 2.0).
