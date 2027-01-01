#!/usr/bin/env python3
"""Judge measurements by the KPIs of docs/kpi.md, for kpi.yml.

usage: kpi.py suspects FIRST
       kpi.py judge FIRST SECOND RESULT [--accepted]
       kpi.py record RESULT DIRECTORY

FIRST and SECOND hold the measurement.json files of measure.py (the compiler)
and editor.py (the language server). A cell is one project in one mode and
setting. `suspects` prints what looks worse than its base in the first
measurement, as a job matrix: it is measured again on another machine. `judge`
compares both measurements: a cell fails only when it is worse on both
machines. It writes RESULT and the summary, and ends with 1 when a KPI is not
met, unless the owner accepted that. `record` appends RESULT to history.jsonl
in DIRECTORY and renders its README.md.
"""

import dataclasses
import json
import os
from pathlib import Path
import statistics
import sys

import compare
import editor
import measure
from measure import percent


@dataclasses.dataclass(frozen=True)
class Limit:
    """How much worse than its base a measure may be, as fractions."""
    suspect: float  # a cell from here on is measured again
    cell: float     # a cell this much worse on both machines fails
    mean: float     # and so does this mean over all the projects


@dataclasses.dataclass(frozen=True)
class Kind:
    """Cells that are measured in one way and judged by the same limits."""
    part: str
    title: str
    cells: dict
    time: Limit
    memory: Limit
    tie: float  # closer to tsrs than this is a tie


COMPILER = Kind("time", "Compiler", measure.CELLS, time=Limit(suspect=0.005, cell=0.01, mean=0.005),
                memory=Limit(suspect=0.05, cell=0.05, mean=0.02), tie=0.01)
# One session has fewer and shorter runs than a compiler's round, and more noise.
EDITOR = Kind("editor", "Editor", editor.CELLS, time=Limit(suspect=0.03, cell=0.05, mean=0.025),
              memory=Limit(suspect=0.10, cell=0.10, mean=0.05), tie=0.03)
KINDS = {kind.part: kind for kind in (COMPILER, EDITOR)}
KIND_OF = {name: kind for kind in KINDS.values() for name in kind.cells}
# A cell is a suspect when chance alone gives its rounds less often than this.
SUSPECT = 0.05
SHOWN = 30     # commits in the history's tables
QUESTIONS = 5  # changed answers named in the summary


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
    def kind(self):
        return KIND_OF[self.name]

    @property
    def state(self):
        return state(self.to_tsrs, self.kind)

    @property
    def to_tsrs(self):
        return self.others["tsrs"][0] if "tsrs" in self.others else None

    @property
    def lead_lost(self):
        return self.to_tsrs is not None and self.state == "lost" and state(self.base_to_tsrs, self.kind) != "lost"


def state(ratio, kind):
    return "won" if ratio <= 1 - kind.tie else "lost" if ratio >= 1 + kind.tie else "tied"


def ratio(rows, side, other, what):
    runs, others = measure.by_round(rows, side, what), measure.by_round(rows, other, what)
    return statistics.median(runs[number] / others[number] for number in runs)


def cells_of(measurements):
    """(project, cell name) -> Cell, of the timed measurements."""
    found = {}
    for measurement in measurements:
        if measurement["part"] not in KINDS:
            continue
        for name, (mode, setting) in KINDS[measurement["part"]].cells.items():
            rows = [row for row in measurement["rows"] if (row["mode"], row["setting"]) == (mode, setting)]
            if not rows:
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


def answers_of(measurements):
    """project -> (questions the change answers in another way than the base, questions asked)."""
    return {measurement["project"]: editor.changed_answers(measurement)
            for measurement in measurements if measurement["part"] == EDITOR.part}


def suspects(cells):
    """(project, cell name) -> what looks worse: "time", "memory" or both."""
    found = {}
    for key, cell in cells.items():
        worse = []
        if cell.wall.change >= 1 + cell.kind.time.suspect and cell.wall.chance < SUSPECT:
            worse.append("time")
        if cell.peak.change >= 1 + cell.kind.memory.suspect:
            worse.append("memory")
        if worse:
            found[key] = worse
    return found


def matrix(found, answers):
    """The jobs that measure the suspects again: one a project and part."""
    jobs = {}
    for project, name in found:
        jobs.setdefault((project, KIND_OF[name].part), []).append(name)
    for project, (changed, _) in answers.items():
        if changed:
            jobs.setdefault((project, EDITOR.part), []).append("answers")
    # The cells tell measure.py what to run; a session of editor.py has them all.
    return [{"project": project, "part": part, "cells": "\n".join(names)} for (project, part), names in jobs.items()]


@dataclasses.dataclass(frozen=True)
class Finding:
    fails: bool
    part: str
    what: str  # "time", "memory" or "answers"
    text: str


def judge(first, second, answers=None, answers_again=None):
    """What the two measurements say about the change against its base."""
    findings = []
    for key, worse in suspects(first).items():
        cell, again = first[key], second.get(key)
        limits = {"time": cell.kind.time, "memory": cell.kind.memory}

        def add(fails, what, text):
            findings.append(Finding(fails, cell.kind.part, what, f"{cell.project}, {cell.name}: {text}"))

        if again is None:
            for what in worse:
                add(True, what, "looks worse and was not measured again")
            continue
        if "time" in worse:
            both = f"{percent(cell.wall.change)}, on another machine {percent(again.wall.change)}"
            repeated = again.wall.change >= 1 + limits["time"].suspect and again.wall.resolved
            if repeated and again.wall.change >= 1 + limits["time"].cell:
                add(True, "time", f"slower than the base ({both})")
            elif repeated and cell.lead_lost and again.lead_lost:
                add(True, "time", f"slower than the base ({both}) and now behind tsrs")
            elif repeated:
                add(False, "time", f"a little slower than the base ({both})")
            else:
                add(False, "time", f"the slowdown did not repeat ({both})")
        if "memory" in worse:
            both = f"{percent(cell.peak.change)}, on another machine {percent(again.peak.change)}"
            fails = again.peak.change >= 1 + limits["memory"].cell
            add(fails, "memory", f"a higher peak than the base ({both})" if fails else f"the higher peak did not repeat ({both})")
    # Every project has a machine of its own, so a mean over all of them is repeated as it is.
    for name, kind in KIND_OF.items():
        group = [cell for cell in first.values() if cell.name == name]
        if len(group) < len(compare.PROJECTS):
            continue
        for what, text, limit, changes in (("time", "slower", kind.time, [cell.wall.change for cell in group]),
                                           ("memory", "a higher peak", kind.memory, [cell.peak.change for cell in group])):
            mean = statistics.geometric_mean(changes)
            if mean >= 1 + limit.mean and (what == "memory" or min(changes) > 1):
                findings.append(Finding(True, kind.part, what,
                                        f"{name}: {text} on average over all the projects ({percent(mean)})"))
    for project, (changed, asked) in (answers or {}).items():
        if not changed:
            continue
        repeated = changed
        if project in (answers_again or {}):
            repeated = [question for question in changed if question in answers_again[project][0]]
        text = f"{project}, editor: {len(repeated)} of {asked} answers differ from the base's"
        if repeated:
            text += ": " + "; ".join(f"`{question}`" for question in repeated[:QUESTIONS]) + (" …" if len(repeated) > QUESTIONS else "")
        else:
            text += f" on both machines ({len(changed)} did on one)"
        findings.append(Finding(bool(repeated), EDITOR.part, "answers", text))
    return sorted(findings, key=lambda finding: not finding.fails)


def count_states(cells):
    states = [cell.state for cell in cells]
    return {name: states.count(name) for name in ("won", "tied", "lost")}


def kpi_rows(cells, findings, answers):
    """The KPI table: name, goal, measured, verdict."""
    failed = {(finding.part, finding.what) for finding in findings if finding.fails}
    rows = []
    for kind in KINDS.values():
        group = [cell for cell in cells.values() if cell.kind == kind]
        if not group:
            continue

        def verdict(what):
            return "**not met**" if (kind.part, what) in failed else "met"

        for name, what, limit, changes in (("time", "time", kind.time, [cell.wall.change for cell in group]),
                                           ("peak", "memory", kind.memory, [cell.peak.change for cell in group])):
            rows.append((f"{kind.title}: {name} against the base",
                         f"no cell {percent(1 + limit.cell)} on two machines, no mean {percent(1 + limit.mean)}",
                         f"mean {percent(statistics.geometric_mean(changes))}, cells {percent(min(changes))} to {percent(max(changes))}",
                         verdict(what)))
        if kind == EDITOR:
            changed, asked = (sum(numbers) for numbers in zip(*((len(changed), asked) for changed, asked in answers.values())))
            rows.append(("Editor: answers", "the base's", f"{changed} of {asked:,} differ on the first machine", verdict("answers")))
        against = [cell for cell in group if cell.to_tsrs is not None]
        if against:
            states = count_states(against)
            rows.append((f"{kind.title}: time against tsrs", "every cell won",
                         f"{states['won']} won, {states['tied']} tied, {states['lost']} lost; "
                         f"mean {percent(statistics.geometric_mean(cell.to_tsrs for cell in against))}",
                         "reached" if states["won"] == len(against) else "open"))
            rows.append((f"{kind.title}: peak against tsrs", "recorded",
                         f"mean {percent(statistics.geometric_mean(cell.others['tsrs'][1] for cell in against))}", "-"))
    return rows


def duration(milliseconds):
    return f"{milliseconds:,.0f} ms" if milliseconds >= 100 else f"{milliseconds:.1f} ms"


def cell_tables(cells):
    lines = []
    for name in KIND_OF:
        group = [cell for cell in cells.values() if cell.name == name]
        if not group:
            continue
        others = [side for side in measure.OTHERS if all(side in cell.others for cell in group)]
        lines += ["", f"### {name}", "",
                  "| Project | ts-sabi | Time against the base (noise) | Peak against the base |"
                  + "".join(f" Time against {side} | Peak against {side} |" for side in others),
                  "| --- |" + " ---: |" * (3 + 2 * len(others))]
        for cell in group:
            against = "".join(f" {percent(cell.others[side][0])}{' ' + cell.state if side == 'tsrs' else ''}"
                              f" | {percent(cell.others[side][1])} |" for side in others)
            lines.append(f"| {cell.project} | {duration(cell.milliseconds)} · {cell.mebibytes:,.0f} MiB "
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
    answers = answers_of(first)
    findings = judge(cells, cells_of(second), answers, answers_of(second))
    fails = any(finding.fails for finding in findings)
    verdict = "met" if not fails else "accepted by the owner" if accepted else "NOT met"
    revisions, versions = first[0]["revisions"], first[0]["versions"]
    lines = [f"## KPIs {verdict}", "",
             f"Change `{revisions['head']}` against its base `{revisions['base']}`"
             + (f", tsrs {versions['tsrs']}" if "tsrs" in versions else "") + f"; {len(cells)} cells.", "",
             "| KPI | Goal | Measured | |", "| --- | --- | --- | --- |",
             *("| " + " | ".join(row) + " |" for row in kpi_rows(cells, findings, answers)), "",
             *(f"- {'**FAILS** ' if finding.fails else ''}{finding.text}" for finding in findings), *cell_tables(cells), ""]
    result = {"revisions": revisions, "versions": versions, "verdict": verdict,
              "findings": [dataclasses.asdict(finding) for finding in findings],
              "cells": [{"project": cell.project, "name": cell.name, "ms": round(cell.milliseconds, 2),
                         "mib": round(cell.mebibytes, 1), "base": [round(cell.wall.change, 4), round(cell.peak.change, 4)],
                         **{side: [round(value, 4) for value in values] for side, values in cell.others.items()}}
                        for cell in cells.values()]}
    return "\n".join(lines) + "\n", result, fails and not accepted


def scoreboard(kind, entry):
    """The wall time of one commit against tsrs, by project."""
    cells = {(cell["project"], cell["name"]): cell["tsrs"][0] for cell in entry["cells"]
             if "tsrs" in cell and cell["name"] in kind.cells}
    if not cells:
        return []
    names = [name for name in kind.cells if any(cell == name for _, cell in cells)]
    lines = ["", f"### {kind.title}", "", "| Project | " + " | ".join(names) + " |", "| --- |" + " ---: |" * len(names)]
    for project in dict.fromkeys(project for project, _ in cells):
        ratios = [cells.get((project, name)) for name in names]
        lines.append(f"| {project} | " + " | ".join(f"{percent(ratio)} {state(ratio, kind)}" if ratio else "" for ratio in ratios) + " |")
    return lines


def development(kind, entries):
    """What the commits brought, the newest first."""
    lines = []
    for entry in reversed(entries):
        cells = [cell for cell in entry["cells"] if "tsrs" in cell and cell["name"] in kind.cells]
        if not cells:
            continue
        means = []
        for name in kind.cells:
            ratios = [cell["tsrs"][0] for cell in cells if cell["name"] == name]
            means.append(percent(statistics.geometric_mean(ratios)) if ratios else "")
        states = [state(cell["tsrs"][0], kind) for cell in cells]
        lines.append(f"| `{entry['revisions']['head'][:9]}` | {entry['date']} | "
                     + ", ".join(str(states.count(name)) for name in ("won", "tied", "lost")) + " | " + " | ".join(means)
                     + f" | {percent(statistics.geometric_mean(cell['tsrs'][1] for cell in cells))}"
                     f" | {percent(statistics.geometric_mean(cell['base'][0] for cell in cells))} |")
    if not lines:
        return []
    return ["", f"### {kind.title}", "",
            "| Commit | Date | Won, tied, lost | " + " | ".join(kind.cells) + " | Peak against tsrs | Time against the commit before |",
            "| --- | --- | --- |" + " ---: |" * (len(kind.cells) + 2), *lines]


def history(entries):
    """The page of the history branch: the newest scoreboard and how it came about."""
    newest, kinds = entries[-1], KINDS.values()
    lines = ["# KPI history", "",
             "Written by the `kpi` workflow after every merge that changes the compiler; the KPIs are defined in "
             "[docs/kpi.md](../main/docs/kpi.md). Hosted Linux runners: ratios of runs on one machine, negative is faster or "
             "lighter.", "",
             f"## Now: `{newest['revisions']['head'][:9]}`, {newest['date']}", "",
             f"Wall time against tsrs {newest['versions'].get('tsrs', '')}.",
             *(line for kind in kinds for line in scoreboard(kind, newest)), "", "## History",
             *(line for kind in kinds for line in development(kind, entries[-SHOWN:]))]
    return "\n".join(lines) + "\n"


def measurements_in(directory):
    found = [json.loads(path.read_text()) for path in sorted(Path(directory).rglob("measurement.json"))]
    found = [measurement for measurement in found if measurement["rows"]]
    if len({json.dumps(measurement["revisions"], sort_keys=True) for measurement in found}) > 1:
        raise SystemExit("measurements of different comparisons")
    return found


def main(arguments):
    if len(arguments) == 2 and arguments[0] == "suspects":
        found = measurements_in(arguments[1])
        print(json.dumps(matrix(suspects(cells_of(found)), answers_of(found))))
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
