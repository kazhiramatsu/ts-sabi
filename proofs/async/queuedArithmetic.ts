async function* items(x: bigint): AsyncGenerator<bigint, bigint, bigint> {
    try {
        yield await (x * x + x);
        if (x) { return x + x; }
        return 0n;
    } finally {
        yield x + 1n;
    }
}

export function queuedArithmetic(x: bigint): Promise<IteratorResult<bigint, bigint>>[] {
    const it = items(x);
    return [it.next(), it.next(x + 2n), it.next()];
}

function queuedArithmetic_responses(x: bigint, result: PromiseSettledResult<IteratorResult<bigint, bigint>>[]): boolean {
    return result.length === 3 &&
        result[0].status === "fulfilled" && result[0].value.done === false && result[0].value.value === x * (x + 1n) &&
        result[1].status === "fulfilled" && result[1].value.done === false && result[1].value.value === 1n + x &&
        result[2].status === "fulfilled" && result[2].value.done === true && result[2].value.value === x * 2n;
}
