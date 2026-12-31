#!/usr/bin/env python3
"""Judge measurements by the KPIs of docs/kpi.md, for kpi.yml.

usage: kpi.py suspects FIRST
       kpi.py judge FIRST SECOND RESULT [--accepted]
       kpi.py record RESULT DIRECTORY

FIRST and SECOND hold the measurement.json files of measure.py. A cell is one
project in one mode and setting. `suspects` prints the cells of the first
measurement that look worse than their base, as a job matrix: they are measured
again on another machine. `judge` compares both measurements: a cell fails
only when it is worse on both machines. It writes RESULT and the summary, and
ends with 1 when a KPI is not met, unless the owner accepted that. `record`
appends RESULT to history.jsonl in DIRECTORY and renders its README.md.
"""

import dataclasses
import json
import os
from pathlib import Path
import statistics
import sys

import compare
import measure
from measure import percent


@dataclasses.dataclass(frozen=True)
class Limit:
    """How much worse than its base a measure may be, as fractions."""
    suspect: float  # a cell from here on is measured again
    cell: float     # a cell this much worse on both machines fails
    mean: float     # and so does this mean over all the projects


TIME = Limit(suspect=0.005, cell=0.01, mean=0.005)
MEMORY = Limit(suspect=0.05, cell=0.05, mean=0.02)
# A cell is a suspect when chance alone gives its rounds less often than this.
SUSPECT = 0.05
# Closer to tsrs than this is a tie.
TIE = 0.01
SHOWN = 30  # commits in the history's table


@dataclasses.dataclass(frozen=True)
class Cell:
    project: str
    name: str
    milliseconds: float
    mebibytes: float
    wall: measure.Difference
    peak: measure.Difference
    # Medians of the rounds' ratios to another compiler: side -> (time, peak).
    others: dict
    base_to_tsrs: float | None

    @property
    def to_tsrs(self):
        return self.others["tsrs"][0] if "tsrs" in self.others else None

    @property
    def lead_lost(self):
        return self.to_tsrs is not None and state(self.to_tsrs) == "lost" and state(self.base_to_tsrs) != "lost"


def state(ratio):
    return "won" if ratio <= 1 - TIE else "lost" if ratio >= 1 + TIE else "tied"


def ratio(rows, side, other, what):
    runs, others = measure.by_round(rows, side, what), measure.by_round(rows, other, what)
    return statistics.median(runs[number] / others[number] for number in runs)


def cells_of(measurements):
    """(project, cell name) -> Cell, of the timed measurements."""
    found = {}
    for measurement in measurements:
        for name, (mode, setting) in measure.CELLS.items():
            rows = [row for row in measurement["rows"] if (row["mode"], row["setting"]) == (mode, setting)]
            if measurement["part"] != "time" or not rows:
                continue
            head = [row for row in rows if row["side"] == "head"]
            others = {side: (ratio(rows, "head", side, "wall_seconds"), ratio(rows, "head", side, "rss_kib"))
                      for side in measure.OTHERS if any(row["side"] == side for row in rows)}
            found[measurement["project"], name] = Cell(
                project=measurement["project"], name=name,
                milliseconds=statistics.median(row["wall_seconds"] for row in head) * 1000,
                mebibytes=statistics.median(row["rss_kib"] for row in head) / 1024,
                wall=measure.differ(rows, "wall_seconds"), peak=measure.differ(rows, "rss_kib"), others=others,
                base_to_tsrs=ratio(rows, "base", "tsrs", "wall_seconds") if "tsrs" in others else None)
    return found


def suspects(cells):
    """(project, cell name) -> what looks worse: "time", "memory" or both."""
    found = {}
    for key, cell in cells.items():
        worse = []
        if cell.wall.change >= 1 + TIME.suspect and cell.wall.chance < SUSPECT:
            worse.append("time")
        if cell.peak.change >= 1 + MEMORY.suspect:
            worse.append("memory")
        if worse:
            found[key] = worse
    return found


def matrix(found):
    """The jobs that measure the suspects again: one a project."""
    projects = {}
    for project, name in found:
        projects.setdefault(project, []).append(name)
    return [{"project": project, "cells": "\n".join(names)} for project, names in projects.items()]


@dataclasses.dataclass(frozen=True)
class Finding:
    fails: bool
    text: str


def judge(first, second):
    """What the two measurements say about the change against its base."""
    findings = []
    for key, worse in suspects(first).items():
        cell, again = first[key], second.get(key)
        where = f"{cell.project}, {cell.name}"
        if again is None:
            findings.append(Finding(True, f"{where}: looks worse and was not measured again"))
            continue
        if "time" in worse:
            both = f"{percent(cell.wall.change)}, on another machine {percent(again.wall.change)}"
            repeated = again.wall.change >= 1 + TIME.suspect and again.wall.resolved
            if repeated and again.wall.change >= 1 + TIME.cell:
                findings.append(Finding(True, f"{where}: slower than the base ({both})"))
            elif repeated and cell.lead_lost and again.lead_lost:
                findings.append(Finding(True, f"{where}: slower than the base ({both}) and now behind tsrs"))
            elif repeated:
                findings.append(Finding(False, f"{where}: a little slower than the base ({both})"))
            else:
                findings.append(Finding(False, f"{where}: the slowdown did not repeat ({both})"))
        if "memory" in worse:
            both = f"{percent(cell.peak.change)}, on another machine {percent(again.peak.change)}"
            fails = again.peak.change >= 1 + MEMORY.cell
            findings.append(Finding(fails, f"{where}: " + (f"a higher peak than the base ({both})" if fails
                                                           else f"the higher peak did not repeat ({both})")))
    # Every project has a machine of its own, so a mean over all of them is repeated as it is.
    for name in measure.CELLS:
        group = [cell for cell in first.values() if cell.name == name]
        if len(group) < len(compare.PROJECTS):
            continue
        for what, limit, changes in (("slower", TIME, [cell.wall.change for cell in group]),
                                     ("a higher peak", MEMORY, [cell.peak.change for cell in group])):
            mean = statistics.geometric_mean(changes)
            if mean >= 1 + limit.mean and (limit is MEMORY or min(changes) > 1):
                findings.append(Finding(True, f"{name}: {what} on average over all the projects ({percent(mean)})"))
    return sorted(findings, key=lambda finding: not finding.fails)


def count_states(ratios):
    states = [state(ratio) for ratio in ratios]
    return {name: states.count(name) for name in ("won", "tied", "lost")}


def kpi_rows(cells, findings):
    """The KPI table: name, goal, measured, verdict."""
    failed = [finding.text for finding in findings if finding.fails]
    walls, peaks = ([getattr(cell, what).change for cell in cells.values()] for what in ("wall", "peak"))
    slow = [text for text in failed if "slower" in text]
    heavy = [text for text in failed if "peak" in text]
    rows = [("Time against the base", f"no cell {percent(1 + TIME.cell)} on two machines, no mean {percent(1 + TIME.mean)}",
             f"mean {percent(statistics.geometric_mean(walls))}, cells {percent(min(walls))} to {percent(max(walls))}",
             "**not met**" if slow else "met"),
            ("Peak against the base", f"no cell {percent(1 + MEMORY.cell)} on two machines, no mean {percent(1 + MEMORY.mean)}",
             f"mean {percent(statistics.geometric_mean(peaks))}, cells {percent(min(peaks))} to {percent(max(peaks))}",
             "**not met**" if heavy else "met")]
    ratios = [cell.to_tsrs for cell in cells.values() if cell.to_tsrs is not None]
    if ratios:
        states = count_states(ratios)
        rows.append(("Time against tsrs", "every cell won",
                     f"{states['won']} won, {states['tied']} tied, {states['lost']} lost; mean {percent(statistics.geometric_mean(ratios))}",
                     "reached" if states["won"] == len(ratios) else "open"))
        heavier = statistics.geometric_mean(cell.others["tsrs"][1] for cell in cells.values() if "tsrs" in cell.others)
        rows.append(("Peak against tsrs", "recorded", f"mean {percent(heavier)}", "-"))
    return rows


def cell_tables(cells):
    lines = []
    for name in measure.CELLS:
        group = [cell for cell in cells.values() if cell.name == name]
        if not group:
            continue
        others = [side for side in measure.OTHERS if all(side in cell.others for cell in group)]
        lines += ["", f"### {name}", "",
                  "| Project | tsc-rs | Time against the base (noise) | Peak against the base |"
                  + "".join(f" Time against {side} | Peak against {side} |" for side in others),
                  "| --- |" + " ---: |" * (3 + 2 * len(others))]
        for cell in group:
            against = "".join(f" {percent(cell.others[side][0])}{' ' + state(cell.others[side][0]) if side == 'tsrs' else ''}"
                              f" | {percent(cell.others[side][1])} |" for side in others)
            lines.append(f"| {cell.project} | {cell.milliseconds:,.0f} ms · {cell.mebibytes:,.0f} MiB "
                         f"| {percent(cell.wall.change)} ({percent(cell.wall.control)}) | {percent(cell.peak.change)} |{against}")
        means = [statistics.geometric_mean(values) for values in (
            [cell.wall.change for cell in group], [cell.peak.change for cell in group],
            *([cell.others[side][index] for cell in group] for side in others for index in (0, 1)))]
        lines.append(f"| mean of {len(group)} | | " + " | ".join(map(percent, means)) + " |")
    return lines


def judged(first, second, accepted):
    """The summary and the result of a run."""
    cells = cells_of(first)
    if not cells:
        raise SystemExit("nothing was measured")
    findings = judge(cells, cells_of(second))
    fails = any(finding.fails for finding in findings)
    verdict = "met" if not fails else "accepted by the owner" if accepted else "NOT met"
    revisions, versions = first[0]["revisions"], first[0]["versions"]
    lines = [f"## KPIs {verdict}", "",
             f"Change `{revisions['head']}` against its base `{revisions['base']}`"
             + (f", tsrs {versions['tsrs']}" if "tsrs" in versions else "") + f"; {len(cells)} cells.", "",
             "| KPI | Goal | Measured | |", "| --- | --- | --- | --- |",
             *("| " + " | ".join(row) + " |" for row in kpi_rows(cells, findings)), "",
             *(f"- {'**FAILS** ' if finding.fails else ''}{finding.text}" for finding in findings), *cell_tables(cells), ""]
    result = {"revisions": revisions, "versions": versions, "verdict": verdict,
              "findings": [dataclasses.asdict(finding) for finding in findings],
              "cells": [{"project": cell.project, "name": cell.name, "ms": round(cell.milliseconds, 1),
                         "mib": round(cell.mebibytes, 1), "base": [round(cell.wall.change, 4), round(cell.peak.change, 4)],
                         **{side: [round(value, 4) for value in values] for side, values in cell.others.items()}}
                        for cell in cells.values()]}
    return "\n".join(lines) + "\n", result, fails and not accepted


def history(entries):
    """The page of the history branch: the newest scoreboard and how it came about."""
    newest = entries[-1]
    commit = newest["revisions"]["head"]
    names = [name for name in measure.CELLS if any(cell["name"] == name and "tsrs" in cell for cell in newest["cells"])]
    lines = ["# KPI history", "",
             "Written by the `kpi` workflow after every merge that changes the compiler; the KPIs are defined in "
             "[docs/kpi.md](../main/docs/kpi.md). Hosted Linux runners: ratios of runs on one machine, negative is faster or "
             "lighter.", "",
             f"## Now: `{commit[:9]}`, {newest['date']}", "",
             f"Wall time against tsrs {newest['versions'].get('tsrs', '')}:", "",
             "| Project | " + " | ".join(names) + " |", "| --- |" + " ---: |" * len(names)]
    projects = list(dict.fromkeys(cell["project"] for cell in newest["cells"]))
    found = {(cell["project"], cell["name"]): cell for cell in newest["cells"]}
    for project in projects:
        ratios = [found.get((project, name), {}).get("tsrs") for name in names]
        lines.append(f"| {project} | " + " | ".join(f"{percent(pair[0])} {state(pair[0])}" if pair else "" for pair in ratios) + " |")
    lines += ["", "## History", "",
              "| Commit | Date | Won, tied, lost | " + " | ".join(names) + " | Peak against tsrs | Time against the commit before |",
              "| --- | --- | --- |" + " ---: |" * (len(names) + 2)]
    for entry in reversed(entries[-SHOWN:]):
        cells = [cell for cell in entry["cells"] if "tsrs" in cell]
        if not cells:
            continue
        means = []
        for name in names:
            ratios = [cell["tsrs"][0] for cell in cells if cell["name"] == name]
            means.append(percent(statistics.geometric_mean(ratios)) if ratios else "")
        states = count_states([cell["tsrs"][0] for cell in cells])
        lines.append(f"| `{entry['revisions']['head'][:9]}` | {entry['date']} | {states['won']}, {states['tied']}, {states['lost']} | "
                     + " | ".join(means) + f" | {percent(statistics.geometric_mean(cell['tsrs'][1] for cell in cells))}"
                     f" | {percent(statistics.geometric_mean(cell['base'][0] for cell in cells))} |")
    return "\n".join(lines) + "\n"


def measurements_in(directory):
    found = [json.loads(path.read_text()) for path in sorted(Path(directory).rglob("measurement.json"))]
    found = [measurement for measurement in found if measurement["rows"]]
    if len({json.dumps(measurement["revisions"], sort_keys=True) for measurement in found}) > 1:
        raise SystemExit("measurements of different comparisons")
    return found


def main(arguments):
    if len(arguments) == 2 and arguments[0] == "suspects":
        found = matrix(suspects(cells_of(measurements_in(arguments[1]))))
        print(json.dumps(found))
    elif len(arguments) in (4, 5) and arguments[0] == "judge" and arguments[4:] in ([], ["--accepted"]):
        first, second = (measurements_in(directory) for directory in arguments[1:3])
        text, result, failed = judged(first, second, accepted=bool(arguments[4:]))
        print(text)
        Path(arguments[3]).write_text(json.dumps(result) + "\n")
        if os.environ.get("GITHUB_STEP_SUMMARY"):
            with open(os.environ["GITHUB_STEP_SUMMARY"], "a") as summary:
                summary.write(text)
        if failed:
            raise SystemExit(1)
    elif len(arguments) == 3 and arguments[0] == "record":
        directory = Path(arguments[2])
        entry = {"date": os.environ["DATE"], **json.loads(Path(arguments[1]).read_text())}
        with open(directory / "history.jsonl", "a") as file:
            file.write(json.dumps(entry) + "\n")
        entries = [json.loads(line) for line in (directory / "history.jsonl").read_text().splitlines()]
        (directory / "README.md").write_text(history(entries))
    else:
        raise SystemExit(__doc__)


if __name__ == "__main__":
    main(sys.argv[1:])
