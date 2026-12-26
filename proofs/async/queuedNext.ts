async function* items(x: bigint): AsyncGenerator<bigint, bigint, bigint> {
    try {
        const y = yield await x;
        return y;
    } finally {
        yield x + 1n;
    }
}

export function queuedNext(x: bigint): Promise<IteratorResult<bigint, bigint>>[] {
    const it = items(x);
    return [it.next(0n), it.next(x - 1n), it.next()];
}

function queuedNext_responses(x: bigint, result: PromiseSettledResult<IteratorResult<bigint, bigint>>[]): boolean {
    return result.length === 3 &&
        result[0].status === "fulfilled" && result[0].value.done === false && result[0].value.value === x &&
        result[1].status === "fulfilled" && result[1].value.done === false && result[1].value.value === x + 1n &&
        result[2].status === "fulfilled" && result[2].value.done === true && result[2].value.value === x - 1n;
}
