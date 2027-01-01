#!/usr/bin/env python3
"""Compare a change with its base on real projects, for compare.yml.

usage: compare.py prepare PROJECT DIRECTORY
       compare.py project PROJECT DIRECTORY BASE HEAD
       compare.py checkers ONE_CHECKER_REPORT FOUR_CHECKER_REPORT

`prepare` fetches the project's pinned revision into DIRECTORY, installs its
locked dependencies without running their scripts and writes the two
configurations the comparison uses.

`project` runs the compilers BASE/compiler and HEAD/compiler on it. With one
worker and one checker, with four of each and at the default settings, the
exit code, stdout, stderr and every emitted file must be the same. Under the
fast preset a diagnostic may depend on the order the files are checked in, so
the two compilers must have one answer in common over several runs, and the
emitted files must be the same in every run. The syntax fingerprints of the
project's sources must be the same too. The work counters are printed, not
compared.

`checkers` compares the one-checker conformance report with the four-checker
one: exactly the known configurations may differ.
"""

import dataclasses
import functools
import hashlib
import os
from pathlib import Path
import json
import re
import shutil
import subprocess
import sys
import tempfile

ROOT = Path(__file__).resolve().parents[2]
sys.path.insert(0, str(ROOT / "scripts"))

NO_EMIT = {"noEmit": True, "declaration": False, "declarationMap": False, "sourceMap": False}
FULL_EMIT = {"noEmit": False, "declaration": True, "declarationMap": True, "sourceMap": True}
SINGLE = {"composite": False, "incremental": False}
NPM = (("npm", "ci", "--ignore-scripts", "--no-audit", "--no-fund"),)


def pnpm(version):
    return (("npm", "install", "--global", f"pnpm@{version}"),
            ("pnpm", "install", "--frozen-lockfile", "--ignore-scripts"))


@dataclasses.dataclass(frozen=True)
class Project:
    repository: str
    revision: str
    install: tuple
    # The least number of files its program must hold: a failed install or a
    # wrong configuration must not pass as "both print the same error".
    files: int
    directory: str = "."
    extends: str = "./tsconfig.json"
    options: dict = dataclasses.field(default_factory=dict)
    no_emit: dict = dataclasses.field(default_factory=lambda: NO_EMIT)
    emit: dict = dataclasses.field(default_factory=lambda: FULL_EMIT)
    exclude: tuple = ()
    # package.json names another package manager than the one that installs.
    drop_package_manager: bool = False
    # A package of the project's pnpm workspace that its program does not need,
    # and the scope only that package installs from: left out of the install.
    leave_out: tuple = ()


# The eight projects of docs/performance.md, at the same revisions.
PROJECTS = {
    "hono": Project("honojs/hono", "8dcd52b92beada28962e818bdca8a137a6beb656", pnpm("12.6.0"), 320,
                    extends="./tsconfig.build.json", options=SINGLE),
    "zod": Project("colinhacks/zod", "2bf7b0630d5378033e90bcee82cb32b0fe04628e", pnpm("12.5.1"), 2100,
                   options={"rootDir": "."}, drop_package_manager=True),
    "effect": Project("Effect-TS/effect", "cbfc7b422046111c439a69ecbce7fc4f4899789d", pnpm("12.5.1"), 620,
                      directory="packages/effect", options=SINGLE, drop_package_manager=True,
                      # JSR packs published versions anew, and pnpm then refuses the lockfile.
                      leave_out=("packages/platform/deno", "@jsr/")),
    # The project's own build writes one of its sources, the diagnostic table.
    "typescript": Project("microsoft/TypeScript", "050880ce59e30b356b686bd3144efe24f875ebc8",
                          (*NPM, ("node", "scripts/processDiagnosticMessages.mjs",
                                  "src/compiler/diagnosticMessages.json")), 249,
                          directory="src/compiler",
                          options={**SINGLE, "emitDeclarationOnly": False, "isolatedDeclarations": False,
                                   "rootDir": "."}),
    "next": Project("vercel/next.js", "1edced6f879e8ea314e133c7c8a6709ab65c4eb3", pnpm("10.33.0"), 2500,
                    directory="packages/next", options={"rootDir": "."},
                    exclude=("./dist/**/*", "./*.d.ts", "future/*.d.ts", "image-types/global.d.ts",
                             "compat/*.d.ts", "legacy/*.d.ts", "types/compiled.d.ts",
                             "navigation-types/*.d.ts", "navigation-types/compat/*.d.ts",
                             "experimental/**/*.d.ts")),
    "vscode": Project("microsoft/vscode", "29b6800099e93591c9a1c930b95b6e9c5657c002", NPM, 9200,
                      directory="src", no_emit={"noEmit": True}, emit={"noEmit": False, **SINGLE}),
    "playwright": Project("microsoft/playwright", "ec31a7bf7ef06a62a4577e2f63a1638c88caa55d", NPM, 1300,
                          options={"rootDir": "."}),
    "vue": Project("vuejs/core", "4ab865a848a1da3d10fb674f857e5fff13094644", pnpm("12.4.2"), 650,
                   options=SINGLE, no_emit={**NO_EMIT, "declaration": True}),
}
NO_EMIT_CONFIG = "tsconfig.compare-noemit.json"
EMIT_CONFIG = "tsconfig.compare-emit.json"

# The compiler's environment variables; a revision from before its rename to
# ts-sabi (January 2027) reads them under the second prefix.
PREFIXES = ("TS_SABI_", "TS_SABI_")


def variables(**settings):
    return {prefix + name: value for prefix in PREFIXES for name, value in settings.items()}


# With these settings a compiler gives one answer in every run.
FIXED = {
    "1 worker, 1 checker": variables(WORKERS="1", CHECKERS="1"),
    "4 workers, 4 checkers": variables(WORKERS="4", CHECKERS="4"),
    "default": {},
}
PRESET = variables(FAST="1")
PRESET_RUNS = 5
# zod has answers that come in one run of 3 and of 60, so 5 runs may miss a
# common one by chance.
PRESET_RUNS_WITHOUT_A_COMMON_ANSWER = 20
COUNTERS = ("Files", "Identifiers", "Symbols", "Types", "Instantiations")

# The configurations whose diagnostics depend on the number of checkers, as
# tsgo's do.
KNOWN_CHECKER_DIFFERENCES = frozenset({
    "compiler/incorrectRecursiveMappedTypeConstraint",
    "compiler/mutuallyRecursiveInference",
    "compiler/typeParameterWithInvalidConstraintType",
    "conformance/recursiveMappedTypes",
})


def configuration(project, options):
    config = {"extends": project.extends, "compilerOptions": {**project.options, **options}}
    if project.exclude:
        config["exclude"] = list(project.exclude)
    return config


def leave_out(workspace, lockfile, package, scope):
    """pnpm's workspace file and lockfile without a package and the scope it installs from."""
    workspace, found = re.subn(r"\Apackages:\n(?:  .*\n)+", rf"\g<0>  - '!{package}'\n", workspace)
    entries = re.split(r"(?m)^(?=  \S|\S)", lockfile)
    kept = [entry for entry in entries if not entry.startswith((f"  {package}:", f"  '{scope}"))]
    if not found or len(kept) == len(entries):
        raise SystemExit(f"{package} is not in the workspace")
    return workspace, "".join(kept)


def prepare(project, directory):
    def run(command, cwd=directory):
        print("+ " + " ".join(command), flush=True)
        subprocess.run(command, cwd=cwd, check=True)

    directory.mkdir(parents=True)
    run(("git", "init", "--quiet"))
    run(("git", "fetch", "--quiet", "--depth", "1", f"https://github.com/{project.repository}", project.revision))
    run(("git", "checkout", "--quiet", "--detach", project.revision))
    if project.drop_package_manager:
        path = directory / "package.json"
        package = json.loads(path.read_text())
        del package["packageManager"]
        path.write_text(json.dumps(package, indent=2) + "\n")
    if project.leave_out:
        paths = directory / "pnpm-workspace.yaml", directory / "pnpm-lock.yaml"
        for path, text in zip(paths, leave_out(*(path.read_text() for path in paths), *project.leave_out)):
            path.write_text(text)
    for command in project.install:
        run(command, cwd=ROOT if "--global" in command else directory)
    for name, options in ((NO_EMIT_CONFIG, project.no_emit), (EMIT_CONFIG, project.emit)):
        path = directory / project.directory / name
        path.write_text(json.dumps(configuration(project, options), indent=2) + "\n")


@dataclasses.dataclass(frozen=True)
class Answer:
    """What one run of a compiler printed and wrote."""
    exit: int
    stdout: bytes
    stderr: bytes
    files: tuple = ()

    @property
    def printed(self):
        return self.exit, self.stdout, self.stderr


def digest(data):
    return hashlib.sha256(data).hexdigest()


def compile_project(binary, directory, config, settings, out=None, arguments=()):
    environment = {name: value for name, value in os.environ.items() if not name.startswith(PREFIXES)}
    environment.update(settings)
    command = [str(binary), "-p", config, "--pretty", "false", *arguments]
    if out is not None:
        shutil.rmtree(out, ignore_errors=True)
        command += ["--outDir", str(out)]
    result = subprocess.run(command, cwd=directory, env=environment, capture_output=True)
    if result.returncode not in (0, 1, 2):
        sys.stderr.write(result.stderr.decode(errors="replace")[-4000:])
        raise SystemExit(f"{' '.join(command)} exited with {result.returncode}")
    files = ()
    if out is not None:
        files = tuple((str(path.relative_to(out)), digest(path.read_bytes()))
                      for path in sorted(out.rglob("*")) if path.is_file())
    return Answer(result.returncode, result.stdout, result.stderr, files)


def difference(base, head):
    """What first differs between two answers, or None."""
    if base.exit != head.exit:
        return f"exit code {base.exit} -> {head.exit}"
    for name in ("stdout", "stderr"):
        old, new = (getattr(answer, name).decode(errors="replace").splitlines() for answer in (base, head))
        if getattr(base, name) != getattr(head, name):
            for number, (a, b) in enumerate(zip(old, new), 1):
                if a != b:
                    return f"{name} line {number}: {a[:200]!r} -> {b[:200]!r}"
            return f"{name}: {len(old)} -> {len(new)} lines"
    old, new = dict(base.files), dict(head.files)
    changed = sorted(name for name in old.keys() | new.keys() if old.get(name) != new.get(name))
    if changed:
        return f"{len(changed)} emitted files, the first {changed[0]}"
    return None


def common_answer(base, head):
    return bool({answer.printed for answer in base} & {answer.printed for answer in head})


def preset_runs(*compilers):
    """The answers of the two compilers, run in turn: more of them while they have none in common."""
    answers = [], []
    while (len(answers[0]) < PRESET_RUNS
           or len(answers[0]) < PRESET_RUNS_WITHOUT_A_COMMON_ANSWER and not common_answer(*answers)):
        for found, compiler in zip(answers, compilers):
            found.append(compiler())
    return answers


def preset_difference(base, head):
    """What tells the runs of the two compilers under the preset apart, or None."""
    if not common_answer(base, head):
        return f"no common answer in {len(base)} and {len(head)} runs; {difference(base[0], head[0])}"
    if len({answer.files for answer in (*base, *head)}) != 1:
        return "the emitted files differ between runs"
    return None


def counters(answer):
    text = answer.stdout.decode(errors="replace")
    found = {name: re.search(rf"^{name}:\s+([\d,]+)\s*$", text, re.M) for name in COUNTERS}
    return {name: int(match[1].replace(",", "")) for name, match in found.items() if match}


def fingerprints(binary, directory):
    from syntax_fingerprint import bench_files

    files = bench_files(directory)
    result = subprocess.run([str(binary), "--files", "-", "--root", str(directory)],
                            input=("\n".join(files) + "\n").encode(), stdout=subprocess.PIPE, cwd=ROOT, check=True)
    return result.stdout.decode().splitlines()


def compare_project(project, directory, base, head):
    directory = directory / project.directory
    rows, failed = [], []

    def record(cell, verdict, detail):
        rows.append((cell, "same" if verdict is None else "DIFFERENT", detail if verdict is None else verdict))
        print(" | ".join(rows[-1]), flush=True)
        if verdict is not None:
            failed.append(cell)

    with tempfile.TemporaryDirectory() as scratch:
        out = Path(scratch) / "out"
        for name, settings in FIXED.items():
            for mode, config, target in (("--noEmit", NO_EMIT_CONFIG, None), ("emit", EMIT_CONFIG, out)):
                old, new = (compile_project(side / "compiler", directory, config, settings, target)
                            for side in (base, head))
                verdict = difference(old, new)
                if target is not None and not old.files:
                    verdict = "nothing was emitted"
                record(f"{mode}, {name}", verdict,
                       f"exit {old.exit}, {len(old.stdout.splitlines())} lines, {len(old.files)} files")
        for mode, config, target in (("--noEmit", NO_EMIT_CONFIG, None), ("emit", EMIT_CONFIG, out)):
            old, new = preset_runs(*(functools.partial(compile_project, side / "compiler", directory, config, PRESET, target)
                                     for side in (base, head)))
            distinct = [len({answer.printed for answer in answers}) for answers in (old, new)]
            record(f"{mode}, preset", preset_difference(old, new),
                   f"{len(old)} runs each, {distinct[0]} and {distinct[1]} distinct answers")

    old, new = (counters(compile_project(side / "compiler", directory, NO_EMIT_CONFIG, FIXED["1 worker, 1 checker"],
                                         arguments=("--extendedDiagnostics",))) for side in (base, head))
    enough = new.get("Files", 0) >= project.files
    record("program size", None if enough else f"{new.get('Files')} files, expected at least {project.files}",
           f"{new.get('Files')} files")
    rows.append(("work counters", "same" if old == new else "changed (recorded, not gated)", f"{old} -> {new}"))
    print(" | ".join(rows[-1]), flush=True)

    old, new = (fingerprints(side / "syntax_fingerprint", directory) for side in (base, head))
    changed = len(set(old) ^ set(new))
    record("syntax fingerprint", None if old == new and old else f"{changed} rows of {len(old)}", f"{len(old)} rows")
    summarize(rows)
    if failed:
        raise SystemExit("different: " + "; ".join(failed))


def summarize(rows):
    path = os.environ.get("GITHUB_STEP_SUMMARY")
    if path:
        with open(path, "a") as summary:
            summary.write("| Comparison | Result | Detail |\n| --- | --- | --- |\n")
            for row in rows:
                summary.write("| " + " | ".join(cell.replace("|", "\\|") for cell in row) + " |\n")


def checker_differences(printed):
    """The configurations conformance_ts71_compare.py lists as differing."""
    if "configurations identical" not in printed:
        raise SystemExit("the reports were not compared")
    return {line[2:].split(" | ", 1)[0] for line in printed.splitlines() if line.startswith("  ")}


def compare_checkers(one, four):
    result = subprocess.run([sys.executable, "scripts/conformance_ts71_compare.py", one, four],
                            cwd=ROOT, stdout=subprocess.PIPE, text=True)
    print(result.stdout, flush=True)
    found = checker_differences(result.stdout)
    if found != KNOWN_CHECKER_DIFFERENCES:
        raise SystemExit(f"new differences: {sorted(found - KNOWN_CHECKER_DIFFERENCES)}; "
                         f"no longer different: {sorted(KNOWN_CHECKER_DIFFERENCES - found)}")


def main(arguments):
    if len(arguments) == 3 and arguments[0] == "prepare":
        prepare(PROJECTS[arguments[1]], Path(arguments[2]).resolve())
    elif len(arguments) == 5 and arguments[0] == "project":
        compare_project(PROJECTS[arguments[1]], *(Path(path).resolve() for path in arguments[2:]))
    elif len(arguments) == 3 and arguments[0] == "checkers":
        compare_checkers(*arguments[1:])
    else:
        raise SystemExit(__doc__)


if __name__ == "__main__":
    main(sys.argv[1:])
