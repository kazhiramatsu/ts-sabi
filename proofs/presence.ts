// Unlike a truthiness test, this guard retains 0n and the empty string.
export function hasValue(x: bigint | string | null | undefined): x is bigint | string {
    return x != null;
}

export const isMissing = (x: bigint | null | undefined): x is null | undefined =>
    null === x || (x) === (undefined);

function isAbsent(x: string | null | undefined): x is null | undefined {
    return undefined == x;
}

function isOnlyNull(x: string | null | undefined): x is null {
    return x == null && x !== undefined;
}

function isSomeText(x: string | null | undefined | boolean): x is string {
    return "string" === (typeof (x)) && null !== x;
}

export function unpack(x: string | bigint | null | undefined): bigint {
    if (!hasValue(x)) return 0n;
    if ("string" !== typeof x) return x;
    return BigInt(x.length);
}

function unpack_ensures(x: string | bigint | null | undefined, r: bigint): boolean {
    if (undefined == x) return r === 0n;
    if (typeof x === "bigint") return r === x;
    return r === BigInt(x.length);
}
