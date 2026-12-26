// Each postcondition accepts only the actual result on small samples.
// The last contract excludes the same boundary case explicitly.
export function blank(): string {
    return "";
}

function blank_ensures(result: string): boolean {
    return result === "" || BigInt(result.length) === 9007199254740991n;
}

export function noItems(): readonly string[] {
    return [];
}

function noItems_ensures(result: readonly string[]): boolean {
    return result.length === 0 || BigInt(result.length) === 4294967295n;
}

export function reject(s: string): boolean {
    return false;
}

function reject_ensures(s: string, result: boolean): boolean {
    return !result || BigInt(s.length) === 9007199254740991n;
}

export function onlyEmpty(): string {
    return "";
}

function onlyEmpty_ensures(result: string): boolean {
    return result === "" || BigInt(result.length) > 9007199254740991n;
}
