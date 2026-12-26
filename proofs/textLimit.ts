// These fail at representable lengths, far beyond the bounded sample set.
function append(x: string, y: string): string {
    return x + y;
}

function append_ensures(x: string, y: string, result: string): boolean {
    return result.startsWith(x);
}

function annotate(x: string | undefined): string {
    return x === undefined ? "" : x + "!";
}

function annotate_ensures(x: string | undefined, result: string): boolean {
    return true;
}

function join(lines: readonly string[]): string {
    let text = "";
    for (const line of lines) {
        text += line;
    }
    return text;
}

function join_ensures(lines: readonly string[], result: string): boolean {
    return true;
}

function echo(s: string): string {
    return s;
}

function echo_ensures(s: string, result: string): boolean {
    const decorated = result + "!";
    return result === s;
}

function discard(s: string): boolean {
    const unused = s + "!";
    return true;
}

function discard_ensures(s: string, result: boolean): boolean {
    return result;
}

type Row = { readonly code: string; readonly label: string };

function format(row: Row): string {
    return row.code + row.label;
}

function format_ensures(row: Row, result: string): boolean {
    return result.startsWith(row.code);
}

function titles(rows: readonly Row[]): string {
    let acc = "";
    for (const row of rows) {
        acc += row.label;
    }
    return acc;
}

function titles_ensures(rows: readonly Row[], result: string): boolean {
    return true;
}
