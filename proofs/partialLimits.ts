// Every actual result is safe and uniquely specified. Other candidates
// and the same inputs can still make the specification fail.
export function clear(s: string): string {
    return "";
}

function clear_ensures(s: string, result: string): boolean {
    const marked = result + "!";
    return result === "";
}

export function empty(): readonly boolean[] {
    return [];
}

function empty_ensures(result: readonly boolean[]): boolean {
    const more = result.concat([true]);
    return result.length === 0;
}

export function keep(s: string): string {
    return s;
}

function keep_ensures(s: string, result: string): boolean {
    return result === s || (s + "!").length === 0;
}

export function guarded(s: string): string {
    return "";
}

function guarded_ensures(s: string, result: string): boolean {
    return result === "" && result + "!" === "!";
}
