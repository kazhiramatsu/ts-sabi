// All actual answers are safe. Only maximum-size candidates distinguish
// these contracts from the ones in ../ambiguousLimits.ts.
export function blank(): string {
    return "";
}

function blank_ensures(result: string): boolean {
    const marked = result + "!";
    return result === "";
}

export function noItems(): readonly string[] {
    return [];
}

function noItems_ensures(result: readonly string[]): boolean {
    const appended = result.concat([""]);
    return result.length === 0;
}

export function reject(s: string): boolean {
    return false;
}

function reject_ensures(s: string, result: boolean): boolean {
    return !result;
}

export function onlyEmpty(): string {
    return "";
}

function onlyEmpty_ensures(result: string): boolean {
    return result === "";
}
