function lossy(x: bigint): bigint {
    return BigInt(Number(x));
}

function lossy_ensures(x: bigint, result: bigint): boolean {
    return result === x;
}

function unchecked(x: number): bigint {
    return BigInt(x);
}

function unchecked_ensures(x: number, result: bigint): boolean {
    return true;
}

function fromFinite(x: number): bigint {
    return Number.isFinite(x) ? BigInt(x) : 0n;
}

function fromFinite_ensures(x: number, result: bigint): boolean {
    return true;
}

function losesSign(x: number): number {
    return Number.isInteger(x) ? Number(BigInt(x)) : x;
}

function losesSign_ensures(x: number, result: number): boolean {
    return Object.is(x, result);
}

function invalidContract(x: number): number {
    return x;
}

function invalidContract_ensures(x: number, result: number): boolean {
    return BigInt(x) === BigInt(result);
}
