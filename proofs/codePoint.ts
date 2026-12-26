// Code points and single code units are present at the same positions.
export function missing(text: string, position: number): boolean {
    return text.codePointAt(position) === undefined;
}

function missing_ensures(text: string, position: number, result: boolean): boolean {
    return result === (text.charAt(position) === "");
}

// Isolating a single code unit prevents a lead surrogate from consuming
// its successor. The two APIs use different sentinels for a miss.
export function isolated(text: string, position: number): number | undefined {
    return text.charAt(position).codePointAt(0);
}

function isolated_ensures(text: string, position: number, result: number | undefined): boolean {
    const code = text.charCodeAt(position);
    if (Number.isNaN(code)) return result === undefined;
    return Object.is(result, code);
}

export function before(text: string): number | undefined {
    return text.codePointAt(-1);
}

function before_ensures(text: string, result: number | undefined): boolean {
    return result === undefined;
}

export function first(text: string): number | undefined {
    return text.codePointAt(0 / 0);
}

function first_ensures(text: string, result: number | undefined): boolean {
    return Object.is(result, text.codePointAt(0));
}

export function scalar(): number | undefined {
    return "😀".codePointAt(0);
}

function scalar_ensures(result: number | undefined): boolean {
    return Object.is(result, 128512);
}

export function trail(): number | undefined {
    return "😀".codePointAt(1.75);
}

function trail_ensures(result: number | undefined): boolean {
    return Object.is(result, 56832);
}

export function unpaired(): boolean {
    return "\uD800A".codePointAt(0) === 55296 && "\uD800".codePointAt(0) === 55296 &&
        "\uDC00".codePointAt(0) === 56320;
}

function unpaired_ensures(result: boolean): boolean {
    return result;
}

export function extremes(): boolean {
    return Object.is("\u0000".codePointAt(-0), 0) &&
        "\uD800\uDC00".codePointAt(-0.75) === 65536 &&
        "\u{10FFFF}".codePointAt(0) === 1114111 &&
        "X".codePointAt(1 / 0) === undefined &&
        "Y".codePointAt(-1 / 0) === undefined;
}

function extremes_ensures(result: boolean): boolean {
    return result;
}
