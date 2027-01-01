#!/usr/bin/env python3
"""Measure the language servers as an editor feels them, for kpi.yml.

usage: editor.py measure PROJECT DIRECTORY COMPILERS OUT ROUNDS MINUTES
       editor.py report DIRECTORY

`measure` takes a project that `compare.py prepare` fetched and the compilers
COMPILERS/compiler-<side>/compiler: the base, the change (head) and, where
they are there, tsrs and tsgo. A session is one server process and one client
that asks one thing after another. It gives the four editor cells of
docs/kpi.md:

  opening      the server starts, one file is opened, its diagnostics arrive
  typing       a statement is typed into that file and deleted again, one
               character at a time; after each the completions there, the
               diagnostics and a hover elsewhere. The cell is the sum of the
               three medians
  all at once  the same again; after each character the six requests an editor
               sends at once, until all of them are answered. The median
  browsing     files across the project are opened, each with its diagnostics,
               symbols, tokens, folding and formatting, and at identifiers
               hovers, definitions, highlights, references, completions and
               signatures. The geometric mean over the kinds of requests of
               their mean times, so that every kind counts alike

The peak of a cell is the server's largest resident set until then.

A round is one session of every server, in an order that rotates, with the
base a second time (again): what separates its two sessions is noise. One more
round before them is not timed; it records a digest of every answer. After
MINUTES no further round begins, but there are always FEWEST of them. The
sessions are written to OUT/measurement.json, which kpi.py judges; `report`
prints the times of every kind of request.
"""

import collections
import hashlib
import json
import os
from pathlib import Path
import re
import statistics
import subprocess
import sys
import tempfile
import threading
import time
from urllib.parse import quote

import compare
import measure

EDITOR = "editor"
OPENING, TYPING, AT_ONCE, BROWSING = "opening", "typing", "all at once", "browsing"
SETTINGS = (OPENING, TYPING, AT_ONCE, BROWSING)
CELLS = {measure.cell_name(EDITOR, setting): (EDITOR, setting) for setting in SETTINGS}
FEWEST = 5
FIRST = "until the first diagnostics"
KEYSTROKE = "all of a keystroke"
ARGUMENTS = {"tsrs": ("--lsp", "-stdio")}
OURS = ("--lsp", "--stdio")
TYPED = "let zz = 1; "
EDITS = 2 * len(TYPED)
BROWSED = 24
KEPT_OPEN = 6
SESSION_LIMIT = 900
SHOWN = 30  # questions listed whose answers changed

CAPABILITIES = {
    "general": {"positionEncodings": ["utf-16"]},
    "textDocument": {
        "synchronization": {"didSave": True},
        "completion": {
            "completionItem": {
                "commitCharactersSupport": True, "documentationFormat": ["markdown", "plaintext"],
                "insertReplaceSupport": True, "labelDetailsSupport": True, "preselectSupport": True,
                "snippetSupport": True, "resolveSupport": {"properties": ["documentation", "detail", "additionalTextEdits"]},
            },
            "completionList": {"itemDefaults": ["commitCharacters", "editRange"]},
        },
        "definition": {"linkSupport": True},
        "typeDefinition": {"linkSupport": True},
        "implementation": {"linkSupport": True},
        "diagnostic": {"relatedInformation": True, "tagSupport": {"valueSet": [1, 2]}},
        "documentSymbol": {"hierarchicalDocumentSymbolSupport": True},
        "foldingRange": {"rangeLimit": 5000, "foldingRange": {"collapsedText": True},
                         "foldingRangeKind": {"valueSet": ["comment", "imports", "region"]}},
        "hover": {"contentFormat": ["markdown", "plaintext"]},
        "publishDiagnostics": {"relatedInformation": True, "tagSupport": {"valueSet": [1, 2]}},
        "semanticTokens": {
            "formats": ["relative"], "requests": {"full": True, "range": True},
            "tokenModifiers": ["declaration", "definition", "readonly", "static", "deprecated", "abstract", "async",
                               "modification", "documentation", "defaultLibrary", "local"],
            "tokenTypes": ["namespace", "class", "enum", "interface", "struct", "typeParameter", "type", "parameter",
                           "variable", "property", "enumMember", "decorator", "event", "function", "method", "macro",
                           "label", "comment", "string", "keyword", "number", "regexp", "operator"],
        },
        "signatureHelp": {"contextSupport": True, "signatureInformation": {
            "activeParameterSupport": True, "documentationFormat": ["markdown", "plaintext"],
            "parameterInformation": {"labelOffsetSupport": True}}},
    },
    "workspace": {"configuration": True, "workspaceFolders": True,
                  "didChangeWatchedFiles": {"dynamicRegistration": True, "relativePatternSupport": True}},
    "window": {"workDoneProgress": True},
}


def uri_of(path):
    return "file://" + quote(str(path))


def language_of(path):
    return {".tsx": "typescriptreact", ".jsx": "javascriptreact", ".js": "javascript", ".mjs": "javascript",
            ".cjs": "javascript"}.get(path.suffix, "typescript")


class Text:
    """A document and its positions in UTF-16."""

    def __init__(self, text):
        self.text = text
        self.starts = [0] + [match.end() for match in re.finditer("\n", text)]

    def at(self, offset):
        low, high = 0, len(self.starts)
        while high - low > 1:
            middle = (low + high) // 2
            low, high = (middle, high) if self.starts[middle] <= offset else (low, middle)
        return {"line": low, "character": len(self.text[self.starts[low]:offset].encode("utf-16-le")) // 2}


CODE = re.compile(r"//[^\n]*|/\*.*?\*/|'(?:\\.|[^'\\\n])*'|\"(?:\\.|[^\"\\\n])*\"|`(?:\\.|[^`\\])*`"
                  r"|(?P<name>[A-Za-z_$][\w$]*)(?P<call>\()?|(?<=[\w)\]])\.(?=[A-Za-z_$])", re.S)


def places(text):
    """Offsets of names, of what follows a dot and of what follows the parenthesis of a call."""
    names, members, calls = [], [], []
    for match in CODE.finditer(text):
        if match["name"]:
            names.append(match.start())
            if match["call"]:
                calls.append(match.end())
        elif match[0] == ".":
            members.append(match.end())
    return names, members, calls


def spread(items, count):
    if len(items) <= count:
        return list(items)
    return [items[int(index * len(items) / count)] for index in range(count)]


class Server:
    def __init__(self, command, directory, errors):
        environment = {name: value for name, value in os.environ.items() if not name.startswith((*compare.PREFIXES, "MIMALLOC_"))}
        self.started = time.perf_counter()
        self.process = subprocess.Popen(command, cwd=directory, env=environment, stdin=subprocess.PIPE,
                                        stdout=subprocess.PIPE, stderr=errors)
        self.watchdog = threading.Timer(SESSION_LIMIT, self.process.kill)
        self.watchdog.start()
        self.sent = 0

    def send(self, message):
        body = json.dumps(message).encode()
        packet = b"Content-Length: %d\r\n\r\n" % len(body) + body
        now = time.perf_counter()
        self.process.stdin.write(packet)
        self.process.stdin.flush()
        return now

    def read(self):
        length = None
        while True:
            line = self.process.stdout.readline()
            if not line:
                raise SystemExit(f"the server ended with {self.process.wait()}")
            line = line.strip()
            if not line:
                break
            name, _, value = line.partition(b":")
            if name.lower() == b"content-length":
                length = int(value)
        body = self.process.stdout.read(length)
        return time.perf_counter(), json.loads(body)

    def ask(self, requests):
        """Send all the requests; their (method, seconds, answer), in the order asked."""
        waiting, answers = {}, {}
        for index, (method, params) in enumerate(requests):
            self.sent += 1
            message = {"jsonrpc": "2.0", "id": self.sent, "method": method}
            if params is not None:
                message["params"] = params
            waiting[self.sent] = index, self.send(message)
        while waiting:
            arrived, message = self.read()
            if "method" in message:
                if "id" in message:
                    result = None
                    if message["method"] == "workspace/configuration":
                        result = [None] * len(message["params"].get("items", []))
                    self.send({"jsonrpc": "2.0", "id": message["id"], "result": result})
            elif message.get("id") in waiting:
                index, sent = waiting.pop(message["id"])
                answers[index] = requests[index][0], arrived - sent, message
        return [answers[index] for index in range(len(requests))]

    def tell(self, method, params):
        self.send({"jsonrpc": "2.0", "method": method, "params": params})

    def peak(self):
        """The largest resident set so far, in KiB."""
        status = Path(f"/proc/{self.process.pid}/status").read_text()
        return int(re.search(r"^VmHWM:\s+(\d+) kB$", status, re.M)[1])

    def close(self):
        try:
            self.ask([("shutdown", None)])
            self.send({"jsonrpc": "2.0", "method": "exit"})
            self.process.stdin.close()
            self.process.wait(timeout=20)
        except (subprocess.TimeoutExpired, BrokenPipeError, SystemExit):
            self.process.kill()
            self.process.wait()
        self.process.stdout.close()
        self.watchdog.cancel()


def canonical(value):
    return json.dumps(value, sort_keys=True, separators=(",", ":"))


def digest(answer):
    """A digest of an answer; the order of its lists does not count (the reference does not fix all of them)."""
    if "error" in answer:
        return "error: " + str(answer["error"].get("message"))[:200]
    result = answer.get("result")
    if isinstance(result, dict) and isinstance(result.get("items"), list):
        result = {**result, "items": sorted(map(canonical, result["items"]))}
    elif isinstance(result, list):
        result = sorted(map(canonical, result))
    return hashlib.sha256(canonical(result).encode()).hexdigest()[:16]


def choose_files(compiler, directory):
    """The program's own sources, and the one to edit: a large one with a return statement in a function."""
    listed = subprocess.run([str(compiler), "-p", compare.NO_EMIT_CONFIG, "--listFilesOnly"], cwd=directory,
                            capture_output=True, text=True).stdout.splitlines()
    files = [Path(line) for line in listed if line.startswith(str(directory)) and "/node_modules/" not in line
             and re.search(r"(?<!\.d)\.(ts|tsx|mts|cts)$", line)]
    files = sorted(path for path in files if path.is_file() and path.stat().st_size > 200)
    by_size = sorted(files, key=lambda path: (path.stat().st_size, str(path)))
    for path in reversed(by_size[:int(len(by_size) * 0.9) + 1]):
        if re.search(r"^[ \t]+return\b", path.read_bytes().decode("utf-8-sig", "replace"), re.M):
            return files, path
    raise SystemExit("no file to edit")


class Session:
    """One server and what it was asked: (setting, method, milliseconds)."""

    def __init__(self, command, root, errors, keep):
        self.server = Server(command, root, errors)
        self.root, self.keep = root, keep
        self.rows, self.answers = [], {}

    def ask(self, setting, key, requests):
        for (method, seconds, answer) in self.server.ask(requests):
            method = method.removeprefix("textDocument/")
            self.rows.append((setting, method, seconds * 1000))
            if self.keep:
                name = f"{setting}: {key} {method}"
                while name in self.answers:
                    name += "'"
                self.answers[name] = digest(answer)

    def open(self, path, text):
        self.server.tell("textDocument/didOpen", {"textDocument": {
            "uri": uri_of(path), "languageId": language_of(path), "version": 1, "text": text}})

    def start(self, path, text):
        self.server.ask([("initialize", {
            "processId": os.getpid(), "locale": "en-US", "rootUri": uri_of(self.root), "capabilities": CAPABILITIES,
            "workspaceFolders": [{"uri": uri_of(self.root), "name": self.root.name}]})])
        self.server.tell("initialized", {})
        self.open(path, text)
        self.ask(OPENING, "first", [("textDocument/diagnostic", {"textDocument": {"uri": uri_of(path)}})])
        self.rows.append((OPENING, FIRST, (time.perf_counter() - self.server.started) * 1000))

    def edit(self, path, text):
        """Type the statement and delete it, twice; yields when the requests in turn and those at once are done."""
        document = {"uri": uri_of(path)}
        place = re.search(r"^[ \t]+(?=return\b)", text, re.M).end()
        names = [offset for offset in places(text)[0] if offset < place]
        elsewhere = Text(text).at(names[len(names) // 2] if names else 0)
        version = 1
        for setting in (TYPING, AT_ONCE):
            typed = 0
            for number in range(EDITS):
                insert = number < len(TYPED)
                now = Text(text[:place] + TYPED[:typed] + text[place:])
                at = place + typed - (0 if insert else 1)
                change = {"range": {"start": now.at(at), "end": now.at(at + (0 if insert else 1))},
                          "text": TYPED[typed] if insert else ""}
                typed += 1 if insert else -1
                version += 1
                cursor = Text(text[:place] + TYPED[:typed] + text[place:]).at(place + typed)
                self.server.tell("textDocument/didChange", {"textDocument": {**document, "version": version},
                                                            "contentChanges": [change]})
                completion = ("textDocument/completion", {"textDocument": document, "position": cursor,
                                                          "context": {"triggerKind": 1}})
                diagnostics = ("textDocument/diagnostic", {"textDocument": document})
                if setting == TYPING:
                    for request in (completion, diagnostics,
                                    ("textDocument/hover", {"textDocument": document, "position": elsewhere})):
                        self.ask(setting, f"{number}", [request])
                else:
                    sent = time.perf_counter()
                    self.ask(setting, f"{number}", [
                        completion, diagnostics,
                        ("textDocument/semanticTokens/full", {"textDocument": document}),
                        ("textDocument/documentSymbol", {"textDocument": document}),
                        ("textDocument/foldingRange", {"textDocument": document}),
                        ("textDocument/documentHighlight", {"textDocument": document, "position": elsewhere})])
                    self.rows.append((setting, KEYSTROKE, (time.perf_counter() - sent) * 1000))
            yield setting

    def browse(self, paths):
        opened = []
        for path in paths:
            text = path.read_bytes().decode("utf-8-sig", "replace")
            document, positions = {"uri": uri_of(path)}, Text(text)
            key = str(path.relative_to(self.root))
            self.open(path, text)
            opened.append(path)
            for method, more in (("diagnostic", {}), ("documentSymbol", {}), ("semanticTokens/full", {}), ("foldingRange", {}),
                                 ("formatting", {"options": {"tabSize": 4, "insertSpaces": True}})):
                self.ask(BROWSING, key, [(f"textDocument/{method}", {"textDocument": document, **more})])
            names, members, calls = places(text)

            def at(offsets, *methods, **more):
                for offset in offsets:
                    position = positions.at(offset)
                    for method in methods:
                        self.ask(BROWSING, f"{key}:{position['line']}:{position['character']}",
                                 [(f"textDocument/{method}", {"textDocument": document, "position": position, **more})])

            at(spread(names, 8), "hover", "definition", "typeDefinition", "documentHighlight")
            at(spread(names, 2), "references", context={"includeDeclaration": True})
            at([offset + 1 for offset in spread(names, 2)], "completion", context={"triggerKind": 1})
            at(spread(members, 2), "completion", context={"triggerKind": 2, "triggerCharacter": "."})
            at(spread(calls, 2), "signatureHelp", context={"triggerKind": 1, "isRetrigger": False})
            if len(opened) > KEPT_OPEN:
                self.server.tell("textDocument/didClose", {"textDocument": {"uri": uri_of(opened.pop(0))}})
        for query in ("create", "Options", "x"):
            self.ask(BROWSING, query, [("workspace/symbol", {"query": query})])


def run_session(command, root, edited, browsed, errors, keep=False):
    """A session's cells (setting -> seconds and peak), its requests' mean times and, to keep, its answers."""
    session = Session(command, root, errors, keep)
    text = edited.read_bytes().decode("utf-8-sig", "replace")
    peaks = {}
    session.start(edited, text)
    peaks[OPENING] = session.server.peak()
    for setting in session.edit(edited, text):
        peaks[setting] = session.server.peak()
    session.browse(browsed)
    peaks[BROWSING] = session.server.peak()
    session.server.close()
    times = collections.defaultdict(list)
    for setting, method, milliseconds in session.rows:
        times[setting, method].append(milliseconds)
    cells = {setting: {"wall_seconds": milliseconds / 1000, "rss_kib": peaks[setting]}
             for setting, milliseconds in felt(times).items()}
    return cells, {f"{setting}: {method}": round(statistics.fmean(values), 3)
                   for (setting, method), values in times.items()}, session.answers


def felt(times):
    """The milliseconds of every cell from those of the requests, (setting, method) -> times."""
    def of(setting):
        return {method: values for (its, method), values in times.items() if its == setting}
    return {OPENING: of(OPENING)[FIRST][0],
            TYPING: sum(statistics.median(values) for values in of(TYPING).values()),
            AT_ONCE: statistics.median(of(AT_ONCE)[KEYSTROKE]),
            BROWSING: statistics.geometric_mean(statistics.fmean(values) for values in of(BROWSING).values())}


def measure_project(name, root, compilers, out, rounds, minutes):
    root = root.resolve()
    directory = root / compare.PROJECTS[name].directory
    out.mkdir(parents=True, exist_ok=True)
    binaries = measure.compilers_in(compilers)
    sides = [*measure.SIDES, *(side for side in measure.OTHERS if side in binaries)]
    files, edited = choose_files(binaries["base"], directory)
    browsed = spread([path for path in files if path != edited], BROWSED)
    measurement = {**measure.described("editor", name, rounds, binaries), "files": len(files),
                   "edited": str(edited.relative_to(root)), "rows": [], "requests": [], "answers": {}}
    print(f"{name}: {len(files)} files; edited: {measurement['edited']} ({edited.stat().st_size} bytes)", flush=True)
    started = time.monotonic()
    with tempfile.TemporaryDirectory(dir="/dev/shm") as scratch:
        for number in range(rounds + 1):
            if number > FEWEST and time.monotonic() - started > minutes * 60:
                break
            first = number % len(sides)
            rows, requests = [], []
            with measure.new_copies(binaries, scratch) as copies:
                for side in sides[first:] + sides[:first]:
                    with open(out / f"{side}.stderr", "ab") as errors:
                        cells, times, answers = run_session([str(copies[side]), *ARGUMENTS.get(side, OURS)], root, edited,
                                                            browsed, errors, keep=number == 0)
                    if number == 0:
                        measurement["answers"][side] = answers
                    rows += [{"side": side, "mode": EDITOR, "setting": setting, "number": number, **row}
                             for setting, row in cells.items()]
                    requests.append({"side": side, "number": number, "milliseconds": times})
            if number:
                measurement["rows"] += rows
                measurement["requests"] += requests
            (out / "measurement.json").write_text(json.dumps(measurement) + "\n")
            print(f"round {number} of {rounds}" if number else "warm-up", flush=True)


def changed_answers(measurement):
    """(what differs between the base and the change, how much was asked).

    A question to which the base itself gives two answers says nothing about the change.
    """
    base, head, again = (measurement["answers"][side] for side in measure.SIDES)
    fixed = [question for question in base if base[question] == again.get(question)]
    return [question for question in fixed if head.get(question) != base[question]], len(fixed)


def report(parts):
    """The mean time of every kind of request, by server."""
    lines = []
    for part in parts:
        sides = list(dict.fromkeys(entry["side"] for entry in part["requests"]))
        names = [side for side in ("base", "again", "head", *measure.OTHERS) if side in sides]
        lines += [f"### Editor, {part['project']}", "",
                  f"{part['files']} files, typed into `{part['edited']}`, {len({entry['number'] for entry in part['requests']})} "
                  f"rounds, {part['processor']}. Milliseconds: the median over the rounds of a request's mean time.", "",
                  f"| Request | {' | '.join(names)} | head / base |" + (" head / tsrs |" if "tsrs" in names else ""),
                  "| --- |" + " ---: |" * (len(names) + 1 + ("tsrs" in names))]
        for request in part["requests"][0]["milliseconds"]:
            of = {side: statistics.median(entry["milliseconds"][request] for entry in part["requests"] if entry["side"] == side)
                  for side in names}
            ratios = [f"{of['head'] / of[side]:.2f}" for side in ("base", "tsrs") if side in of]
            lines.append(f"| {request} | {' | '.join(f'{of[side]:,.2f}' for side in names)} | {' | '.join(ratios)} |")
        changed, asked = changed_answers(part)
        lines += ["", f"Answers of the change unlike the base's: {len(changed)} of {asked}."]
        lines += [f"- `{question}`" for question in changed[:SHOWN]]
        if "tsgo" in part["answers"]:
            for side in ("base", "head"):
                unlike = sum(part["answers"][side].get(question) != answer for question, answer in part["answers"]["tsgo"].items())
                lines.append(f"Answers of {side} unlike tsgo's: {unlike} of {len(part['answers']['tsgo'])}.")
        lines.append("")
    return "\n".join(lines) + "\n"


def main(arguments):
    if len(arguments) == 7 and arguments[0] == "measure":
        name, *paths = arguments[1:5]
        measure_project(name, *(Path(path).resolve() for path in paths), int(arguments[5]), float(arguments[6]))
    elif len(arguments) == 2 and arguments[0] == "report":
        parts = [json.loads(path.read_text()) for path in sorted(Path(arguments[1]).rglob("measurement.json"))]
        print(report([part for part in parts if part["part"] == "editor" and part["rows"]]))
    else:
        raise SystemExit(__doc__)


if __name__ == "__main__":
    main(sys.argv[1:])
