#!/usr/bin/env python3
"""Measure a change against its base on real projects, for measure.yml.

usage: measure.py project PROJECT DIRECTORY BASE HEAD OUT ROUNDS COUNTS
       measure.py report DIRECTORY

`project` runs the compilers BASE/tsc-rs and HEAD/tsc-rs on a project that
`compare.py prepare` fetched, all on this machine: with and without emit, on
one thread, at the default settings and under the fast preset. A round runs
each of these with the base, the change and the base again, one process at a
time and in an order that rotates from round to round; one more round before
them is not recorded. Then, on one thread, Cachegrind counts the instructions
of each compiler COUNTS times. On one thread and at the default settings the
two compilers must print the same, or nothing is reported. The runs are
written to OUT/measurement.json.

`report` prints the tables of every measurement.json below DIRECTORY.
"""

from concurrent.futures import ThreadPoolExecutor
import dataclasses
import hashlib
import json
import math
import os
from pathlib import Path
import shutil
import statistics
import subprocess
import sys
import tempfile

import compare
import pgo_measure

MODES = {"--noEmit": compare.NO_EMIT_CONFIG, "emit": compare.EMIT_CONFIG}
ONE_THREAD = "one thread"
PRESET = "preset"
SETTINGS = {ONE_THREAD: compare.FIXED["1 worker, 1 checker"], "default settings": {}, PRESET: compare.PRESET}
# The base runs twice a round: what separates its two runs is noise.
SIDES = ("base", "head", "again")
COUNT_TIMEOUT = 5400
# A change is called resolved when chance alone gives it less often than this.
RESOLVED = 0.01


def processor():
    models = [line.split(":", 1)[1].strip() for line in Path("/proc/cpuinfo").read_text().splitlines()
              if line.startswith("model name")]
    return f"{models[0]}, {len(models)} threads"


def measure_project(name, directory, base, head, out, rounds, counts):
    project = compare.PROJECTS[name]
    directory = directory / project.directory
    binaries = {"base": base / "tsc-rs", "head": head / "tsc-rs", "again": base / "tsc-rs"}
    environment = {key: value for key, value in os.environ.items() if not key.startswith("TSRS_")}
    files = compare.counters(compare.compile_project(
        binaries["base"], directory, compare.NO_EMIT_CONFIG, {}, arguments=("--extendedDiagnostics",))).get("Files", 0)
    if files < project.files:
        raise SystemExit(f"{files} files, expected at least {project.files}")

    measurement = {
        "project": name, "files": files, "rounds": rounds, "processor": processor(),
        "image": os.environ.get("ImageVersion"),
        "valgrind": subprocess.check_output(["valgrind", "--version"], text=True).strip(),
        "revisions": {side: (path / "revision").read_text().strip() for side, path in (("base", base), ("head", head))},
        "sha256": {side: hashlib.sha256(binaries[side].read_bytes()).hexdigest() for side in ("base", "head")},
        "runs": [], "counts": [],
    }
    answers = {}

    def save():
        out.mkdir(parents=True, exist_ok=True)
        (out / "measurement.json").write_text(json.dumps(measurement, indent=1) + "\n")

    # Emitted files go to memory: no disk writes of one run during the next.
    with tempfile.TemporaryDirectory(dir="/dev/shm") as scratch:
        def run(side, mode, setting, number, count=False):
            prefix = Path(scratch) / f"{'count' if count else 'run'}-{number}-{mode}-{setting}-{side}"
            emitted = Path(f"{prefix}.out")
            command = [str(binaries[side]), "-p", MODES[mode], "--pretty", "false"]
            if mode == "emit":
                command += ["--outDir", str(emitted)]
            row, answer = pgo_measure.sample(command, prefix, directory, {**environment, **SETTINGS[setting]},
                                             count=count, timeout=COUNT_TIMEOUT if count else 600)
            if mode == "emit":
                if not emitted.is_dir():
                    raise SystemExit(f"{prefix.name}: nothing was emitted")
                shutil.rmtree(emitted)
            # Under the preset a diagnostic may depend on the order the files are checked in.
            if setting != PRESET and answers.setdefault((mode, setting), answer) != answer:
                raise SystemExit(f"{prefix.name}: printed something else than the run before it")
            return {"side": side, "mode": mode, "setting": setting, "number": number, **row}

        for number in range(rounds + 1):
            first = number % len(SIDES)
            for setting in SETTINGS:
                for mode in MODES:
                    rows = [run(side, mode, setting, number) for side in SIDES[first:] + SIDES[:first]]
                    if number > 0:
                        measurement["runs"] += rows
            print(f"round {number} of {rounds}" if number else "warm-up", flush=True)
            save()

        # Other processes do not change a count, so these run side by side.
        tasks = [(side, mode, number) for number in range(1, counts + 1) for mode in MODES for side in ("base", "head")]
        with ThreadPoolExecutor(os.cpu_count()) as pool:
            for row in pool.map(lambda task: run(task[0], task[1], ONE_THREAD, task[2], count=True), tasks):
                measurement["counts"].append(row)
                print(f"{row['mode']} {row['side']} {row['number']}: {row['ir']:,} instructions", flush=True)
                save()


@dataclasses.dataclass(frozen=True)
class Difference:
    """A change against its base in one measure, over the rounds of one table row."""
    base: float      # the median of all runs of the base
    change: float    # the median of head / base, each run against the two of the base in its round
    control: float   # the median of again / base
    lower: int       # in how many of those 2 * rounds comparisons the change was lower
    rounds: int

    @property
    def resolved(self):
        return chance(self.lower, self.rounds) < RESOLVED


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


def differ(runs, measure):
    values = {side: {row["number"]: row[measure] for row in runs if row["side"] == side} for side in SIDES}
    rounds = sorted(values["head"])
    ratios = [values["head"][number] / values[side][number] for number in rounds for side in ("base", "again")]
    return Difference(
        base=statistics.median([*values["base"].values(), *values["again"].values()]),
        change=statistics.median(ratios),
        control=statistics.median(values["again"][number] / values["base"][number] for number in rounds),
        lower=sum(ratio < 1 for ratio in ratios), rounds=len(rounds))


def percent(ratio):
    return f"{(ratio - 1) * 100:+.2f} %"


def cell(difference):
    change = percent(difference.change)
    if difference.resolved:
        change = f"**{change}**"
    return f"{change} ({percent(difference.control)}, {difference.lower}/{2 * difference.rounds})"


def time_table(measurements, mode, setting):
    lines = [f"### {mode}, {setting}", "",
             "| Project | Base wall | Wall | CPU time | Base peak | Peak |", "| --- | ---: | ---: | ---: | ---: | ---: |"]
    columns = []
    for measurement in measurements:
        runs = [row for row in measurement["runs"] if (row["mode"], row["setting"]) == (mode, setting)]
        if not runs:
            continue
        wall, cpu, peak = (differ(runs, measure) for measure in ("wall_seconds", "cpu_seconds", "rss_kib"))
        columns.append((wall, cpu, peak))
        lines.append(f"| {measurement['project']} | {wall.base * 1000:,.0f} ms | {cell(wall)} | {cell(cpu)} "
                     f"| {peak.base / 1024:,.0f} MiB | {cell(peak)} |")
    if columns:
        wall, cpu, peak = (f"{percent(statistics.geometric_mean(item.change for item in column))} "
                           f"({percent(statistics.geometric_mean(item.control for item in column))})"
                           for column in zip(*columns))
        lines.append(f"| mean of {len(columns)} | | {wall} | {cpu} | | {peak} |")
    return [*lines, ""]


def count_table(measurements):
    lines = ["### Instructions, one thread", "",
             "| Project | Run | Base | Change | Spread of base, of change |", "| --- | --- | ---: | ---: | ---: |"]
    for measurement in measurements:
        for mode in MODES:
            base, head = ([row["ir"] for row in measurement["counts"] if (row["mode"], row["side"]) == (mode, side)]
                          for side in ("base", "head"))
            if not base or not head:
                continue
            spreads = [max(values) / min(values) for values in (base, head)]
            change = min(head) / min(base)
            text = percent(change)
            if abs(change - 1) > max(spreads) - 1:
                text = f"**{text}**"
            lines.append(f"| {measurement['project']} | {mode} | {min(base) / 1e9:,.3f} G | {text} "
                         f"| {percent(spreads[0])}, {percent(spreads[1])} |")
    return [*lines, ""]


def report(measurements):
    revisions = {json.dumps(measurement["revisions"], sort_keys=True) for measurement in measurements}
    if len(revisions) != 1:
        raise SystemExit(f"measurements of {len(revisions)} different comparisons")
    order = list(compare.PROJECTS)
    measurements = sorted(measurements, key=lambda measurement: order.index(measurement["project"]))
    first = measurements[0]
    lines = [f"Base `{first['revisions']['base']}`, change `{first['revisions']['head']}`.", "",
             "Each cell is the change against the base, then in parentheses the base against itself (the noise) and in "
             "how many of the comparisons the change was lower; every run of the change is compared with the two runs "
             f"of the base in its round. Bold: chance alone gives this less than once in {1 / RESOLVED:.0f} cells. "
             "Negative is faster or lighter.", ""]
    for mode in MODES:
        for setting in SETTINGS:
            lines += time_table(measurements, mode, setting)
    if any(measurement["counts"] for measurement in measurements):
        lines += count_table(measurements)
        lines += ["The smallest count of each compiler under Cachegrind. Bold: larger than the spread between the "
                  "counts of one compiler. Fewer instructions alone are not a speed-up.", ""]
    lines += ["| Project | Rounds | Runner |", "| --- | ---: | --- |"]
    lines += [f"| {measurement['project']} | {len({row['number'] for row in measurement['runs']})} of "
              f"{measurement['rounds']} | {measurement['processor']} |" for measurement in measurements]
    lines += ["", "Shared Linux runners: compare numbers only within one row, and not with the records made on macOS. "
              "Peak is the maximum resident set, which includes mapped files."]
    return "\n".join(lines) + "\n"


def main(arguments):
    if len(arguments) == 8 and arguments[0] == "project":
        name, *paths, rounds, counts = arguments[1:]
        if int(rounds) < 1:
            raise SystemExit("at least one round is needed")
        measure_project(name, *(Path(path).resolve() for path in paths), int(rounds), int(counts))
    elif len(arguments) == 2 and arguments[0] == "report":
        found = [json.loads(path.read_text()) for path in Path(arguments[1]).rglob("measurement.json")]
        found = [measurement for measurement in found if measurement["runs"]]
        if not found:
            raise SystemExit("nothing was measured")
        text = report(found)
        print(text)
        summary = os.environ.get("GITHUB_STEP_SUMMARY")
        if summary:
            with open(summary, "a") as output:
                output.write(text)
    else:
        raise SystemExit(__doc__)


if __name__ == "__main__":
    main(sys.argv[1:])
