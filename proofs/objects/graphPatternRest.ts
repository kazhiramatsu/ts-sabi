export function remaining(x: bigint): bigint {
    const pair = { a: x, b: 2n * x, c: 3n * x };
    const box = { tail: { b: 0n, c: 0n } };
    ({ a: pair.b, ...box.tail } = pair);
    return box.tail.b + box.tail.c;
}

function remaining_ensures(x: bigint, result: bigint): boolean {
    return result === 4n * x;
}
