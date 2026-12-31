#!/usr/bin/env python3
"""Record the language servers with perf, the samples by the request being answered (a diagnosis; not for merging).

usage: lsp_account.py PROJECT DIRECTORY COMPILERS OUT ROUNDS
"""

import bisect
import collections
import gzip
import json
import os
from pathlib import Path
import re
import subprocess
import sys
import tempfile

import compare
import lsp_measure as lsp
import measure

FRAME = re.compile(r"^\s+([0-9a-f]+) (.*) \((.*)\)$")
HEAD = re.compile(r"^(.*?)\s+(\d+)\s+(\d+\.\d+):")


def fold(path, arrivals):
    """(phase, method) -> stacks, outermost frame first; a sample belongs to the next answer that arrived."""
    times = [when for _, _, when in arrivals]
    found = collections.defaultdict(collections.Counter)
    script = subprocess.Popen(["perf", "script", "-i", str(path), "--max-stack", "2000", "--no-inline",
                               "-F", "comm,tid,time,ip,sym,dso"], stdout=subprocess.PIPE, text=True, errors="replace")
    head, frames = None, []

    def close():
        if head is None:
            return
        place = bisect.bisect_left(times, float(head[3]))
        label = arrivals[place][:2] if place < len(arrivals) else ("end", "shutdown")
        found[label][";".join([head[1].strip(), *reversed(frames)])] += 1

    for line in script.stdout:
        frame = FRAME.match(line)
        if frame:
            kernel = "[k]" if frame[3].startswith(("[kernel", "[guest")) else ""
            name = frame[2] if frame[2] != "[unknown]" else f"[{Path(frame[3]).name}]"
            frames.append(kernel + name.replace(";", ":"))
        elif line.strip():
            close()
            head, frames = HEAD.match(line), []
    close()
    if script.wait():
        raise SystemExit("perf script failed")
    return found


def main(name, root, compilers, out, rounds):
    root = root.resolve()
    directory = root / compare.PROJECTS[name].directory
    out.mkdir(parents=True, exist_ok=True)
    print(measure.processor(), os.uname().release, flush=True)
    files, edited = lsp.choose_files(compilers / "compiler-head" / "compiler", directory)
    browsed = lsp.spread([path for path in files if path != edited], lsp.BROWSED)
    text = edited.read_bytes().decode("utf-8-sig", "replace")
    records = {}
    with tempfile.TemporaryDirectory(dir="/dev/shm") as scratch:
        probe = subprocess.run(["perf", "record", "-q", "-e", "cycles", "-o", f"{scratch}/probe", "true"], capture_output=True)
        event = "cycles" if probe.returncode == 0 else "cpu-clock"
        print("event:", event, flush=True)
        for number in range(rounds + 1):
            sides = ["head", "tsrs", "tsgo"]
            for side in sides[number % 3:] + sides[:number % 3]:
                data = Path(scratch) / "perf.data"
                command = ["perf", "record", "-q", "-e", event, "-F", "1999", "-k", "CLOCK_MONOTONIC", "--call-graph", "fp",
                           "-o", str(data), "--", str(compilers / f"compiler-{side}" / "compiler"), *lsp.ARGUMENTS.get(side, lsp.OURS)]
                with open(out / f"{side}.stderr", "ab") as errors:
                    session = lsp.Session(command, directory, root, errors, False)
                    session.start(edited, text)
                    session.edit(edited, text)
                    session.browse(browsed)
                    session.server.close()
                if number:
                    record = records.setdefault(side, {"stacks": collections.defaultdict(collections.Counter), "rows": []})
                    for label, stacks in fold(data, session.arrivals).items():
                        record["stacks"][label] += stacks
                    record["rows"].append(session.rows)
                print(f"round {number}: {side} asked {sum(row[2] for row in session.rows) / 1000:.1f} s, {data.stat().st_size >> 20} MiB", flush=True)
    result = [{"project": name, "side": side, "event": event, "runs": rounds, "rows": record["rows"],
               "stacks": [[*label, stacks] for label, stacks in record["stacks"].items()]} for side, record in records.items()]
    for row in result:
        total = sum(sum(stacks.values()) for _, _, stacks in row["stacks"])
        print(row["side"], "samples", total, {f"{phase} {method}": sum(stacks.values()) for phase, method, stacks in row["stacks"]}, flush=True)
    with gzip.open(out / "stacks.json.gz", "wt") as file:
        json.dump(result, file)


if __name__ == "__main__":
    main(sys.argv[1], *map(Path, sys.argv[2:5]), int(sys.argv[5]))
