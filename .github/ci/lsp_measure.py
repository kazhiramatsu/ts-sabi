#!/usr/bin/env python3
"""Measure language servers on a real project with one generated editor session.

usage: lsp_measure.py measure PROJECT DIRECTORY COMPILERS OUT ROUNDS
       lsp_measure.py report DIRECTORY

`measure` takes a project that `compare.py prepare` fetched and the compilers
COMPILERS/compiler-<side>/compiler: tsc-rs (head, and base when there is one),
tsrs and tsgo. A session is one server process and one client that asks one
thing after another:

  start   the server starts, one file is opened, its diagnostics arrive
  edit    a statement is typed into that file and deleted again, one character
          at a time; after each the completions there, the diagnostics and a
          hover elsewhere
  burst   the same edits; after each the requests an editor sends at once,
          until all of them are answered
  browse  files across the project are opened, each with its diagnostics,
          symbols, tokens, folding and formatting, and at identifiers hovers,
          definitions, highlights, references, completions and signatures

A round is one session of every server, in an order that rotates; the first
side runs a second time (again), so that what separates its two runs is noise.
The first round is not timed: it records a digest of every answer.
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
import threading
import time
from urllib.parse import quote

import compare

ARGUMENTS = {"tsrs": ("--lsp", "-stdio")}
OURS = ("--lsp", "--stdio")
TYPED = "let zz = 1; "
EDITS = 2 * len(TYPED)
BROWSED = 24
KEPT_OPEN = 6
SESSION_LIMIT = 900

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
        environment = {name: value for name, value in os.environ.items() if not name.startswith(("TSRS_", "MIMALLOC_"))}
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
        statm = Path(f"/proc/{self.process.pid}/statm").read_text().split()
        self.resident = getattr(self, "resident", [])
        self.resident.append((requests[0][0], int(statm[1]) * 4 // 1024))
        return [answers[index] for index in range(len(requests))]

    def tell(self, method, params):
        self.send({"jsonrpc": "2.0", "method": method, "params": params})

    def memory(self):
        status = Path(f"/proc/{self.process.pid}/status").read_text()
        found = {name: int(re.search(rf"^{name}:\s+(\d+) kB$", status, re.M)[1]) // 1024 for name in ("VmHWM", "VmRSS")}
        found["Threads"] = int(re.search(r"^Threads:\s+(\d+)$", status, re.M)[1])
        kinds, kind = collections.Counter(), None
        for line in Path(f"/proc/{self.process.pid}/smaps").read_text().splitlines():
            words = line.split()
            if re.fullmatch(r"[0-9a-f]+-[0-9a-f]+", words[0]):
                first, last = (int(word, 16) for word in words[0].split("-"))
                region = (first - 0x4000_0000_0000) >> 38
                if len(words) > 5:
                    kind = words[5] if words[5].startswith("[") else "file"
                elif 0 <= region < 64:
                    kind = f"store {region}"
                elif 0x3f00_0000_0000 <= first < 0x3f08_0000_0000:
                    kind = "arena"
                elif last - first > 200 << 20 and "w" in words[1]:
                    kind = "large anonymous"
                else:
                    kind = "anonymous"
                kinds[f"{kind} mappings"] += 1
            elif words[0] == "Rss:":
                kinds[kind] += int(words[1])
        found["kinds"] = {kind: count if kind.endswith("mappings") else round(count / 1024, 1) for kind, count in kinds.items() if count}
        return found

    def close(self):
        try:
            self.ask([("shutdown", None)])
            self.send({"jsonrpc": "2.0", "method": "exit"})
            self.process.stdin.close()
            self.process.wait(timeout=20)
        except (subprocess.TimeoutExpired, BrokenPipeError, SystemExit):
            self.process.kill()
            self.process.wait()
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
    def __init__(self, command, directory, root, errors, keep):
        self.server = Server(command, root, errors)
        self.directory, self.root, self.keep = directory, root, keep
        self.rows, self.answers = [], {}

    def ask(self, phase, key, requests):
        for (method, seconds, answer) in self.server.ask(requests):
            method = method.removeprefix("textDocument/")
            self.rows.append((phase, method, round(seconds * 1000, 3)))
            if self.keep:
                name = f"{phase} {key} {method}"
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
        self.ask("start", "first", [("textDocument/diagnostic", {"textDocument": {"uri": uri_of(path)}})])
        self.rows.append(("start", "until the first diagnostics", round((time.perf_counter() - self.server.started) * 1000, 3)))

    def edit(self, path, text):
        """Type the statement and delete it, twice: with the requests in turn, then with them at once."""
        document = {"uri": uri_of(path)}
        place = re.search(r"^[ \t]+(?=return\b)", text, re.M).end()
        names = [offset for offset in places(text)[0] if offset < place]
        elsewhere = Text(text).at(names[len(names) // 2] if names else 0)
        version = 1
        for phase in ("edit", "burst"):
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
                if phase == "edit":
                    for request in (completion, diagnostics,
                                    ("textDocument/hover", {"textDocument": document, "position": elsewhere})):
                        self.ask(phase, f"{number}", [request])
                else:
                    sent = time.perf_counter()
                    self.ask(phase, f"{number}", [
                        completion, diagnostics,
                        ("textDocument/semanticTokens/full", {"textDocument": document}),
                        ("textDocument/documentSymbol", {"textDocument": document}),
                        ("textDocument/foldingRange", {"textDocument": document}),
                        ("textDocument/documentHighlight", {"textDocument": document, "position": elsewhere})])
                    self.rows.append((phase, "all of a keystroke", round((time.perf_counter() - sent) * 1000, 3)))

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
                self.ask("browse", key, [(f"textDocument/{method}", {"textDocument": document, **more})])
            names, members, calls = places(text)

            def at(offsets, *methods, **more):
                for offset in offsets:
                    position = positions.at(offset)
                    for method in methods:
                        self.ask("browse", f"{key}:{position['line']}:{position['character']}",
                                 [(f"textDocument/{method}", {"textDocument": document, "position": position, **more})])

            at(spread(names, 8), "hover", "definition", "typeDefinition", "documentHighlight")
            at(spread(names, 2), "references", context={"includeDeclaration": True})
            at([offset + 1 for offset in spread(names, 2)], "completion", context={"triggerKind": 1})
            at(spread(members, 2), "completion", context={"triggerKind": 2, "triggerCharacter": "."})
            at(spread(calls, 2), "signatureHelp", context={"triggerKind": 1, "isRetrigger": False})
            if len(opened) > KEPT_OPEN:
                self.server.tell("textDocument/didClose", {"textDocument": {"uri": uri_of(opened.pop(0))}})
        for query in ("create", "Options", "x"):
            self.ask("browse", query, [("workspace/symbol", {"query": query})])


def run_session(command, directory, root, edited, browsed, errors, keep):
    session = Session(command, directory, root, errors, keep)
    memory = {}
    text = edited.read_bytes().decode("utf-8-sig", "replace")
    session.start(edited, text)
    memory["start"] = session.server.memory()
    session.edit(edited, text)
    memory["edit"] = session.server.memory()
    session.browse(browsed)
    memory["browse"] = session.server.memory()
    memory["steps"] = session.server.resident
    session.server.close()
    return {"rows": session.rows, "memory": memory, "answers": session.answers}


def measure_project(name, root, compilers, out, rounds):
    root = root.resolve()
    directory = root / compare.PROJECTS[name].directory
    out.mkdir(parents=True, exist_ok=True)
    built = sorted((path.name.removeprefix("compiler-") for path in compilers.glob("compiler-*")),
                   key=lambda side: (side in ("tsrs", "tsgo"), side))
    sides = [*built, "again"]
    files, edited = choose_files(compilers / f"compiler-{built[0]}" / "compiler", directory)
    browsed = spread([path for path in files if path != edited], BROWSED)
    print(f"{name}: {len(files)} files; edited: {edited.relative_to(root)} ({edited.stat().st_size} bytes)", flush=True)
    result = {"project": name, "files": len(files), "edited": str(edited.relative_to(root)),
              "size": edited.stat().st_size, "sides": sides, "answers": {}, "sessions": []}
    if os.environ.get("OPENINGS"):
        text = edited.read_bytes().decode("utf-8-sig", "replace")
        for number in range(int(os.environ["OPENINGS"]) + 1):
            for side in sides[number % len(sides):] + sides[:number % len(sides)]:
                source = built[0] if side == "again" else side
                command = [str(compilers / f"compiler-{source}" / "compiler"), *ARGUMENTS.get(source, OURS)]
                with open(out / f"{side}.stderr", "ab") as errors:
                    session = Session(command, directory, root, errors, number == 0)
                    session.start(edited, text)
                    peak = session.server.memory()["VmHWM"]
                    session.server.close()
                if number == 0:
                    result["answers"][side] = session.answers
                else:
                    result["sessions"].append({"round": number, "side": side, "rows": session.rows, "peak": peak})
        (out / "measurement.json").write_text(json.dumps(result))
        kinds = [row[1] for row in result["sessions"][0]["rows"]]
        for side in sides:
            mine = [session for session in result["sessions"] if session["side"] == side]
            times = [statistics.median(session["rows"][index][2] for session in mine) for index in range(len(kinds))]
            print(f"{name} {side:8} peak {statistics.median(session['peak'] for session in mine):6.0f} MiB  "
                  + "  ".join(f"{kind} {time:.1f}" for kind, time in zip(kinds, times))
                  + ("" if result["answers"][side] == result["answers"][built[0]] or side == "tsrs" else "  ANSWERS DIFFER"), flush=True)
        return
    for number in range(rounds + 1):
        order = sides[number % len(sides):] + sides[:number % len(sides)]
        for side in order:
            source = built[0] if side == "again" else side
            command = [str(compilers / f"compiler-{source}" / "compiler"), *ARGUMENTS.get(source, OURS)]
            began = time.perf_counter()
            with open(out / f"{side}.stderr", "ab") as errors:
                session = run_session(command, directory, root, edited, browsed, errors, number == 0)
            print(f"round {number}: {side:6} {time.perf_counter() - began:6.1f} s, asked {sum(row[2] for row in session['rows']) / 1000:6.1f} s,"
                  f" peak {session['memory']['browse']['VmHWM']} MiB", flush=True)
            if number == 0:
                result["answers"][side] = session["answers"]
            else:
                result["sessions"].append({"round": number, "side": side, "rows": session["rows"], "memory": session["memory"]})
            (out / "measurement.json").write_text(json.dumps(result))
    report([result])


def figures(session):
    """What a session is judged by: name -> value."""
    groups = collections.defaultdict(list)
    for phase, method, milliseconds in session["rows"]:
        groups[phase, method].append(milliseconds)
    found = {}
    for (phase, method), values in groups.items():
        if phase == "start":
            if method != "diagnostic":
                found[f"start: {method}"] = values[0]
        elif phase == "edit" or method == "all of a keystroke":
            found[f"{phase}: {method}, median"] = statistics.median(values)
            found[f"{phase}: {method}, slowest"] = max(values)
        elif phase == "browse":
            found[f"browse: {method}, sum of {len(values)}"] = sum(values)
    found["edit: sum"] = sum(value for (phase, _), values in groups.items() if phase == "edit" for value in values)
    found["browse: sum"] = sum(value for (phase, _), values in groups.items() if phase == "browse" for value in values)
    for phase, memory in session["memory"].items():
        if phase == "steps":
            continue
        found[f"peak after {phase}, MiB"] = memory["VmHWM"]
    return found


def report(results):
    lines = []
    for result in results:
        sides = result["sides"]
        by_side = {side: [figures(session) for session in result["sessions"] if session["side"] == side] for side in sides}
        rounds = len(by_side[sides[0]])
        lines += ["", f"### {result['project']}: {result['files']} files, edits in {result['edited']} ({result['size']} bytes), {rounds} rounds", "",
                  "| ms | " + " | ".join(sides) + " | " + " | ".join(f"{sides[0]} / {side}" for side in sides[1:]) + " |",
                  "| --- |" + " ---: |" * (2 * len(sides) - 1)]
        for name in by_side[sides[0]][0]:
            values = [statistics.median(figure[name] for figure in by_side[side] if name in figure) if any(name in figure for figure in by_side[side])
                      else float("nan") for side in sides]
            lines.append(f"| {name} | " + " | ".join(f"{value:,.1f}" for value in values) + " | "
                         + " | ".join(f"{values[0] / value:.2f}" if value else "-" for value in values[1:]) + " |")
        reference = result["answers"].get("tsgo", {})
        for side in sides:
            if side == "tsgo" or not reference:
                continue
            different = [key for key, value in reference.items() if result["answers"][side].get(key) != value]
            kinds = collections.Counter(f"{key.split()[0]} {key.rstrip(chr(39)).split()[-1]}" for key in different)
            lines.append(f"\nanswers of {side} unlike tsgo's: {len(different)} of {len(reference)}"
                         + (f" ({', '.join(f'{kind} {count}' for kind, count in kinds.most_common())})" if different else ""))
    text = "\n".join(lines)
    print(text, flush=True)
    if os.environ.get("GITHUB_STEP_SUMMARY"):
        with open(os.environ["GITHUB_STEP_SUMMARY"], "a") as summary:
            summary.write(text + "\n")


if __name__ == "__main__":
    if sys.argv[1] == "measure":
        measure_project(sys.argv[2], *map(Path, sys.argv[3:6]), int(sys.argv[6]))
    else:
        report([json.loads(path.read_text()) for path in sorted(Path(sys.argv[2]).rglob("measurement.json"))])
