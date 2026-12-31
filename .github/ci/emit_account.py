#!/usr/bin/env python3
"""Record tsc-rs and tsrs with perf and write their folded stacks (a diagnosis; not for merging).

usage: emit_account.py PROJECT DIRECTORY COMPILERS OUT ROUNDS
"""

import collections
import gzip
import json
import os
from pathlib import Path
import re
import statistics
import subprocess
import sys
import tempfile
import time

import compare
import measure

# (setting, mode): how many samples a second and a thread.
CELLS = {(measure.ONE_THREAD, "--noEmit"): 3997, (measure.DEFAULT, "--noEmit"): 1999, (measure.PRESET, "--noEmit"): 1999}
FRAME = re.compile(r"^\s+([0-9a-f]+) (.*) \((.*)\)$")


def fold(path):
    """Stacks, outermost frame first, and how many samples each has."""
    stacks = collections.Counter()
    script = subprocess.Popen(["perf", "script", "-i", str(path), "--max-stack", "2000", "--no-inline",
                               "-F", "comm,tid,ip,sym,dso"], stdout=subprocess.PIPE, text=True, errors="replace")
    thread, frames = None, []
    for line in script.stdout:
        frame = FRAME.match(line)
        if frame:
            kernel = "[k]" if frame[3].startswith("[kernel") or frame[3].startswith("[guest") else ""
            name = frame[2] if frame[2] != "[unknown]" else f"[{Path(frame[3]).name}]"
            frames.append(kernel + name.replace(";", ":"))
        elif line.strip():
            thread, frames = line.split()[-1].rstrip(":"), []
        elif thread is not None:
            stacks[";".join([thread, *reversed(frames)])] += 1
            thread, frames = None, []
    if thread is not None:
        stacks[";".join([thread, *reversed(frames)])] += 1
    if script.wait():
        raise SystemExit("perf script failed")
    return stacks


def main(name, directory, compilers, out, rounds):
    project = compare.PROJECTS[name]
    directory = directory / project.directory
    out.mkdir(parents=True, exist_ok=True)
    clean = {key: value for key, value in os.environ.items() if not key.startswith(("TSRS_", "MIMALLOC_"))}
    print(measure.processor(), os.uname().release, flush=True)
    records = {}
    with tempfile.TemporaryDirectory(dir="/dev/shm") as scratch:
        # A counter of cycles where the machine has one; else the clock.
        probe = subprocess.run(["perf", "record", "-q", "-e", "cycles", "-o", f"{scratch}/probe", "true"], capture_output=True)
        event = "cycles" if probe.returncode == 0 else "cpu-clock"
        print("event:", event, flush=True)
        for number in range(rounds + 1):
            for (setting, mode), frequency in CELLS.items():
                sides = ["head", "tsrs"] if number % 2 else ["tsrs", "head"]
                for side in sides:
                    with tempfile.TemporaryDirectory(dir=scratch) as emitted:
                        command = [str(compilers / f"compiler-{side}" / "compiler"), "-p", measure.MODES[mode], "--pretty", "false"]
                        command += measure.OTHERS[side][setting] if side in measure.OTHERS else []
                        command += ["--outDir", emitted] if mode == "emit" else []
                        environment = clean if side in measure.OTHERS else {**clean, **measure.SETTINGS[setting]}
                        data = Path(scratch) / "perf.data"
                        started, before = time.perf_counter(), os.times()
                        subprocess.run(["perf", "record", "-q", "-e", event, "-F", str(frequency), "--call-graph", "fp",
                                        "-o", str(data), "--", *command], cwd=directory, env=environment,
                                       stdout=subprocess.DEVNULL, stderr=subprocess.DEVNULL)
                        wall, after = time.perf_counter() - started, os.times()
                    if number:
                        record = records.setdefault((side, mode, setting), {"stacks": collections.Counter(), "wall": [], "user": [], "system": []})
                        record["stacks"] += fold(data)
                        record["wall"].append(wall)
                        record["user"].append(after.children_user - before.children_user)
                        record["system"].append(after.children_system - before.children_system)
            print(f"round {number} of {rounds}", flush=True)
    rows = []
    for (side, mode, setting), record in records.items():
        total = sum(record["stacks"].values())
        kernel = sum(count for stack, count in record["stacks"].items() if stack.rsplit(";", 1)[-1].startswith("[k]"))
        rows.append({"project": name, "side": side, "mode": mode, "setting": setting, "event": event, "processor": measure.processor(),
                     "runs": rounds, **{key: statistics.median(record[key]) for key in ("wall", "user", "system")},
                     "samples": total, "kernel": kernel, "stacks": record["stacks"]})
        print(f"{side:5} {mode:9} {setting:16} wall {rows[-1]['wall'] * 1000:6.0f} ms  user {rows[-1]['user'] * 1000:6.0f}  system {rows[-1]['system'] * 1000:6.0f}"
              f"  samples {total}, in the kernel {100 * kernel / total:.1f} %", flush=True)
    with gzip.open(out / "stacks.json.gz", "wt") as file:
        json.dump(rows, file)


if __name__ == "__main__":
    main(sys.argv[1], *map(Path, sys.argv[2:5]), int(sys.argv[5]))
