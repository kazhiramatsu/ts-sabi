#!/usr/bin/env python3
"""Measure a change against its base and the other compilers, for kpi.yml.

usage: measure.py time PROJECT DIRECTORY COMPILERS OUT ROUNDS MINUTES [CELL ...]
       measure.py count PROJECT DIRECTORY COMPILERS OUT TIMES
       measure.py report DIRECTORY

Both measurements take a project that `compare.py prepare` fetched and the
compilers COMPILERS/compiler-<side>/compiler: the base, the change (head) and,
where they are there, tsrs and tsgo. They run on one machine, with and without
emit. A CELL is a mode and a setting, as in "--noEmit, one thread"; without
one all of them are measured. kpi.py judges the measurements.

`time` measures on one thread, at the default settings and under the fast
preset. A round runs each of these with every compiler that has the setting,
and with the base a second time, one process at a time and in an order that
rotates from round to round. Every round takes new copies of the compilers.
One more round before them is not recorded. After MINUTES no further round
begins, but there are always FEWEST of them.

`count` counts the instructions of the base, the change and tsrs on one thread
with Cachegrind, TIMES times each.

On one thread and at the default settings the base and the change must print
the same, or nothing is reported. The runs are written to
OUT/measurement.json; `report` prints the tables of every such file below
DIRECTORY. The language servers are measured by editor.py.
"""

from concurrent.futures import ThreadPoolExecutor
import contextlib
import dataclasses
import hashlib
import json
import os
from pathlib import Path
import shutil
import statistics
import subprocess
import sys
import tempfile
import time

import compare
import pgo_measure

MODES = {"--noEmit": compare.NO_EMIT_CONFIG, "emit": compare.EMIT_CONFIG}
ONE_THREAD = "one thread"
DEFAULT = "default settings"
PRESET = "preset"
SETTINGS = {ONE_THREAD: compare.FIXED["1 worker, 1 checker"], DEFAULT: {}, PRESET: compare.PRESET}
# The base runs twice a round: what separates its two runs is noise.
SIDES = ("base", "head", "again")
# The options that give the other compilers the same setting.
OTHERS = {"tsgo": {DEFAULT: ()}, "tsrs": {ONE_THREAD: ("--singleThreaded",), DEFAULT: (), PRESET: ("--fast",)}}
BUILT = ("base", "head", *OTHERS)
COUNTED = ("base", "head", "tsrs")
FEWEST = 8
TIME_LIMIT = 600
COUNT_LIMIT = 5400
# A change is called resolved when chance alone gives it less often than this.
RESOLVED = 0.01


def processor():
    models = [line.split(":", 1)[1].strip() for line in Path("/proc/cpuinfo").read_text().splitlines()
              if line.startswith("model name")]
    return f"{models[0]}, {len(models)} threads"


def others_with(setting, built=BUILT):
    return [name for name, settings in OTHERS.items() if setting in settings and name in built]


def cell_name(mode, setting):
    return f"{mode}, {setting}"


CELLS = {cell_name(mode, setting): (mode, setting) for setting in SETTINGS for mode in MODES}


def compilers_in(directory):
    """side -> compiler; the base is there twice."""
    found = {side: directory / f"compiler-{side}" / "compiler" for side in BUILT
             if side in ("base", "head") or (directory / f"compiler-{side}").is_dir()}
    return {**found, "again": found["base"]}


def described(part, name, amount, binaries):
    """What a measurement says about itself beside its rows."""
    built = [side for side in binaries if side != "again"]
    return {
        "project": name, "part": part, "amount": amount, "processor": processor(),
        "image": os.environ.get("ImageVersion"),
        "revisions": {side: (binaries[side].parent / "revision").read_text().strip() for side in built},
        "versions": {side: subprocess.check_output([str(binaries[side]), "--version"], text=True).strip()
                     for side in built},
        "sha256": {side: hashlib.sha256(binaries[side].read_bytes()).hexdigest() for side in built},
    }


@contextlib.contextmanager
def new_copies(binaries, scratch):
    """Every compiler in a new file, for one round.

    Where its file lies in memory makes a compiler up to 3 % faster or slower, for as long as the file is there:
    two copies of one compiler would differ in every round. With new files that is noise between the rounds.
    """
    with tempfile.TemporaryDirectory(dir=scratch) as directory:
        copies = {}
        for side, binary in binaries.items():
            copies[side] = Path(directory) / f"compiler-{side}" / "compiler"
            copies[side].parent.mkdir()
            shutil.copyfile(binary, copies[side])
            copies[side].chmod(0o755)
        yield copies


def measure_project(part, name, directory, compilers, out, amount, minutes=None, cells=()):
    cells = {CELLS[cell] for cell in cells or CELLS}
    project = compare.PROJECTS[name]
    directory = directory / project.directory
    binaries = compilers_in(compilers)
    built = [side for side in binaries if side != "again"]
    environment = {key: value for key, value in os.environ.items() if not key.startswith(compare.PREFIXES)}
    for side in built:
        files = compare.counters(compare.compile_project(
            binaries[side], directory, compare.NO_EMIT_CONFIG, {}, arguments=("--extendedDiagnostics",))).get("Files", 0)
        if files < project.files:
            raise SystemExit(f"{side}: {files} files, expected at least {project.files}")

    measurement = {**described(part, name, amount, binaries), "rows": []}
    answers = {}

    def save(rows):
        measurement["rows"] += rows
        out.mkdir(parents=True, exist_ok=True)
        (out / "measurement.json").write_text(json.dumps(measurement, indent=1) + "\n")

    # Emitted files go to memory: no disk writes of one run during the next.
    with tempfile.TemporaryDirectory(dir="/dev/shm") as scratch:
        def run(compiler, side, mode, setting, number):
            label = f"{number}-{mode}-{setting}-{side}"
            command = [str(compiler), "-p", MODES[mode], "--pretty", "false"]
            if side in OTHERS:
                command += OTHERS[side][setting]
            with tempfile.TemporaryDirectory(dir=scratch) as emitted:
                if mode == "emit":
                    command += ["--outDir", emitted]
                row, answer = pgo_measure.sample(
                    command, Path(scratch) / label, directory,
                    environment if side in OTHERS else {**environment, **SETTINGS[setting]},
                    count=part == "count", timeout=COUNT_LIMIT if part == "count" else TIME_LIMIT)
                if mode == "emit" and not any(Path(emitted).iterdir()):
                    raise SystemExit(f"{label}: nothing was emitted")
            # Under the preset a diagnostic may depend on the order the files are checked in.
            if side not in OTHERS and setting != PRESET and answers.setdefault((mode, setting), answer) != answer:
                raise SystemExit(f"{label}: printed something else than the run before it")
            return {"side": side, "mode": mode, "setting": setting, "number": number, **row}

        if part == "time":
            started = time.monotonic()
            for number in range(amount + 1):
                if minutes and number > FEWEST and time.monotonic() - started > minutes * 60:
                    break
                rows = []
                with new_copies(binaries, scratch) as copies:
                    for setting in SETTINGS:
                        sides = [*SIDES, *others_with(setting, built)]
                        first = number % len(sides)
                        for mode in MODES:
                            if (mode, setting) in cells:
                                rows += [run(copies[side], side, mode, setting, number)
                                         for side in sides[first:] + sides[:first]]
                save(rows if number > 0 else [])
                print(f"round {number} of {amount}" if number else "warm-up", flush=True)
        else:
            # Other processes do not change a count, so these run side by side.
            tasks = [(binaries[side], side, mode, ONE_THREAD, number)
                     for number in range(1, amount + 1) for mode in MODES for side in COUNTED if side in built]
            with ThreadPoolExecutor(os.cpu_count()) as pool:
                for row in pool.map(lambda task: run(*task), tasks):
                    save([row])
                    print(f"{row['mode']} {row['side']} {row['number']}: {row['ir']:,} instructions", flush=True)


@dataclasses.dataclass(frozen=True)
class Difference:
    """A change against its base in one measure, over the rounds of one table row."""
    base: float      # the median of all runs of the base
    change: float    # the median of head / base, each run against the two of the base in its round
    control: float   # the median of again / base
    lower: int       # in how many of those 2 * rounds comparisons the change was lower
    rounds: int

    @property
    def chance(self):
        return chance(self.lower, self.rounds)

    @property
    def resolved(self):
        return self.chance < RESOLVED


def chance(lower, rounds):
    """How often equally fast compilers give `lower`, or a number as far from the middle.

    In a round the change is lower than none, one or both runs of the base.
    When all three are equally fast, each of these has probability 1/3.
    """
    ways = [1]
    for _ in range(rounds):
        ways = [sum(ways[max(0, index - 2):index + 1]) for index in range(len(ways) + 2)]
    distance = abs(lower - rounds)
    return sum(number for index, number in enumerate(ways) if abs(index - rounds) >= distance) / 3 ** rounds


def by_round(rows, side, measure):
    return {row["number"]: row[measure] for row in rows if row["side"] == side}


def differ(rows, measure):
    base, head, again = (by_round(rows, side, measure) for side in SIDES)
    ratios = [head[number] / runs[number] for number in head for runs in (base, again)]
    return Difference(
        base=statistics.median([*base.values(), *again.values()]), change=statistics.median(ratios),
        control=statistics.median(again[number] / base[number] for number in head),
        lower=sum(ratio < 1 for ratio in ratios), rounds=len(head))


def percent(ratio):
    return f"{(ratio - 1) * 100:+.2f} %"


def mean(ratios):
    return percent(statistics.geometric_mean(ratios))


def cell(difference):
    change = percent(difference.change)
    if difference.resolved:
        change = f"**{change}**"
    return f"{change} ({percent(difference.control)}, {difference.lower}/{2 * difference.rounds})"


def rows_of(measurement, mode, setting):
    return [row for row in measurement["time"] if (row["mode"], row["setting"]) == (mode, setting)]


def change_table(measurements, mode, setting):
    """The change against its base."""
    lines = ["| Project | Base wall | Wall | CPU time | Base peak | Peak |", "| --- | ---: | ---: | ---: | ---: | ---: |"]
    columns = []
    for measurement in measurements:
        rows = rows_of(measurement, mode, setting)
        wall, cpu, peak = (differ(rows, measure) for measure in ("wall_seconds", "cpu_seconds", "rss_kib"))
        columns.append((wall, cpu, peak))
        lines.append(f"| {measurement['project']} | {wall.base * 1000:,.0f} ms | {cell(wall)} | {cell(cpu)} "
                     f"| {peak.base / 1024:,.0f} MiB | {cell(peak)} |")
    wall, cpu, peak = (f"{mean(item.change for item in column)} ({mean(item.control for item in column)})"
                       for column in zip(*columns))
    return [*lines, f"| mean of {len(columns)} | | {wall} | {cpu} | | {peak} |", ""]


def compiler_table(measurements, mode, setting):
    """The compilers side by side, as in the README, and the change against tsrs."""
    others = others_with(setting, {row["side"] for measurement in measurements for row in rows_of(measurement, mode, setting)})
    if "tsrs" not in others:
        return []
    names = [" ".join((name, *OTHERS[name][setting])) for name in others]
    lines = [f"| Project | {' | '.join(names)} | ts-sabi | Wall against tsrs | CPU time against tsrs | Peak against tsrs |",
             "| --- |" + " ---: |" * (len(others) + 4)]
    columns = []
    for measurement in measurements:
        rows = rows_of(measurement, mode, setting)
        medians = []
        for side in (*others, "head"):
            wall, peak = (statistics.median(by_round(rows, side, measure).values())
                          for measure in ("wall_seconds", "rss_kib"))
            medians.append(f"{wall * 1000:,.0f} ms · {peak / 1024:,.0f} MiB")
        cells, column = [], []
        for measure in ("wall_seconds", "cpu_seconds", "rss_kib"):
            head, tsrs = (by_round(rows, side, measure) for side in ("head", "tsrs"))
            ratios = [head[number] / tsrs[number] for number in head]
            column.append(statistics.median(ratios))
            cells.append(f"{percent(column[-1])} ({sum(ratio < 1 for ratio in ratios)}/{len(ratios)})")
        columns.append(column)
        lines.append(f"| {measurement['project']} | {' | '.join((*medians, *cells))} |")
    means = [mean(column) for column in zip(*columns)]
    return [*lines, f"| mean of {len(columns)} |{' |' * (len(others) + 1)} {' | '.join(means)} |", ""]


def count_table(measurements):
    lines = ["| Project | Run | Base | Change | Spread of base, of change | tsrs | Change against tsrs |",
             "| --- | --- | ---: | ---: | ---: | ---: | ---: |"]
    for measurement in measurements:
        for mode in MODES:
            base, head, tsrs = ([row["ir"] for row in measurement["count"] if (row["mode"], row["side"]) == (mode, side)]
                                for side in COUNTED)
            if not base or not head or not tsrs:
                continue
            spreads = [max(counts) / min(counts) for counts in (base, head)]
            change = min(head) / min(base)
            text = percent(change)
            if abs(change - 1) > max(spreads) - 1:
                text = f"**{text}**"
            lines.append(f"| {measurement['project']} | {mode} | {min(base) / 1e9:,.3f} G | {text} "
                         f"| {percent(spreads[0])}, {percent(spreads[1])} | {min(tsrs) / 1e9:,.3f} G "
                         f"| {percent(min(head) / min(tsrs))} |")
    return [*lines, ""]


def report(parts):
    for key in ("revisions", "versions"):
        if len({json.dumps(part[key], sort_keys=True) for part in parts}) != 1:
            raise SystemExit(f"measurements of different comparisons: their {key} differ")
    found = {name: {"project": name, "time": [], "count": []} for name in compare.PROJECTS}
    for part in parts:
        found[part["project"]][part["part"]] = part["rows"]
    timed = [measurement for measurement in found.values() if measurement["time"]]
    counted = [measurement for measurement in found.values() if measurement["count"]]

    revisions, versions = parts[0]["revisions"], parts[0]["versions"]
    others = [f"{name} `{versions[name]}` (`{revisions[name][:9]}`)" for name in OTHERS if name in revisions]
    lines = [f"Base `{revisions['base']}`, change `{revisions['head']}`."
             + (f" The other compilers: {', '.join(others)}." if others else "")
             + " The Rust compilers are plain release builds without PGO.", ""]
    if timed:
        lines += ["In the first table of each kind a cell is the change against the base, then in parentheses the base "
                  "against itself (the noise) and in how many of the comparisons the change was lower; every run of the "
                  "change is compared with the two runs of the base in its round. Bold: chance alone gives this less "
                  f"than once in {1 / RESOLVED:.0f} cells. The second table shows the compilers side by side (median "
                  "wall time and peak; ts-sabi is the change), and the change against tsrs with the number of rounds in "
                  "which it was lower. Negative is faster or lighter.", ""]
        for setting in (DEFAULT, PRESET, ONE_THREAD):
            for mode in MODES:
                there = [measurement for measurement in timed if rows_of(measurement, mode, setting)]
                if there:
                    lines += [f"### {cell_name(mode, setting)}", "", *change_table(there, mode, setting),
                              *compiler_table(there, mode, setting)]
    if counted:
        lines += ["### Instructions, one thread", "", *count_table(counted),
                  "The smallest count of each compiler under Cachegrind. Bold: larger than the spread between the "
                  "counts of one compiler. Fewer instructions alone are not a speed-up.", ""]
    lines += ["| Project | Measured | Runner |", "| --- | --- | --- |"]
    for part in sorted(parts, key=lambda part: (list(found).index(part["project"]), part["part"] == "count")):
        done = len({row["number"] for row in part["rows"]})
        lines.append(f"| {part['project']} | {part['part']}, {done} of {part['amount']} | {part['processor']} |")
    lines += ["", "Shared Linux runners: compare numbers only within one row, and not with the records made on macOS. "
              "Peak is the maximum resident set, which includes mapped files."]
    return "\n".join(lines) + "\n"


def main(arguments):
    if len(arguments) >= 6 and arguments[0] in ("time", "count"):
        part, name, *paths = arguments[:5]
        amount, *more = arguments[5:]
        if int(amount) < 1:
            raise SystemExit("at least one run is needed")
        measure_project(part, name, *(Path(path).resolve() for path in paths), int(amount),
                        float(more[0]) if more else None, more[1:])
    elif len(arguments) == 2 and arguments[0] == "report":
        parts = [json.loads(path.read_text()) for path in sorted(Path(arguments[1]).rglob("measurement.json"))]
        parts = [part for part in parts if part["part"] in ("time", "count") and part["rows"]]
        print(report(parts) if parts else "The compiler was not measured.\n")
    else:
        raise SystemExit(__doc__)


if __name__ == "__main__":
    main(sys.argv[1:])
