// A call to a later declaration and a local binding.
export function distance(x: bigint, y: bigint): bigint {
    const delta = x - y;
    return abs(delta);
}

function distance_ensures(x: bigint, y: bigint, result: bigint): boolean {
    return result >= 0n && (result === x - y || result === y - x);
}

function abs(x: bigint): bigint {
    if (x < 0n) return -x;
    return x;
}

function abs_ensures(x: bigint, result: bigint): boolean {
    return result >= 0n && (result === x || result === -x);
}

export function choose(x: bigint, y: bigint, larger: boolean): bigint {
    if (larger) {
        return x >= y ? x : y;
    } else {
        return x <= y ? x : y;
    }
}

function choose_ensures(x: bigint, y: bigint, larger: boolean, result: bigint): boolean {
    return (result === x || result === y) &&
        (larger ? result >= x && result >= y : result <= x && result <= y);
}

export function isText(x: string | number): x is string {
    return typeof x === "string";
}

export function label(prefix: string, name: string): string {
    if (prefix === "" || BigInt(prefix.length) + 1n + BigInt(name.length) > 9007199254740991n) {
        return name;
    }
    return (prefix + "：") + name;
}

function label_ensures(prefix: string, name: string, result: string): boolean {
    if (BigInt(prefix.length) + BigInt(name.length) >= 9007199254740991n) return result === name;
    return result === (prefix === "" ? name : prefix + ("：" + name));
}

export function magnitude(x: number): number {
    return x < 0 ? -x : x;
}

function magnitude_ensures(x: number, result: number): boolean {
    return x !== x ? result !== result :
        result >= 0 && (result === x || result === -x);
}

// Both the implementation and the contract must avoid division by zero.
export function quotient(x: bigint, y: bigint): bigint {
    if (y === 0n) return 0n;
    return x / y;
}

function quotient_ensures(x: bigint, y: bigint, result: bigint): boolean {
    return y === 0n ? result === 0n : result * y + x % y === x;
}

export function textOrEmpty(x: string | number): string {
    if (isText(x)) return x;
    return "";
}

function textOrEmpty_ensures(x: string | number, result: string): boolean {
    return typeof x === "string" ? result === x : result === "";
}
