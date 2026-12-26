function triple(n: bigint): bigint {
    return n + n;
}

function triple_ensures(n: bigint, result: bigint): boolean {
    return result === n * 3n;
}

export = triple;
