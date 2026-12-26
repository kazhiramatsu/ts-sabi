async function* items(x: bigint): AsyncGenerator<bigint, bigint, bigint> {
    try {
        const y = yield await x;
        return y;
    } finally {
        yield x + 1n;
    }
}

export function queuedThrow(x: bigint): Promise<IteratorResult<bigint, bigint>>[] {
    const it = items(x);
    return [it.next(), it.throw(x + 3n), it.next(x + 4n), it.return(x + 5n)];
}

function queuedThrow_responses(x: bigint, result: PromiseSettledResult<IteratorResult<bigint, bigint>>[]): boolean {
    return result.length === 4 &&
        result[0].status === "fulfilled" && result[0].value.done === false && result[0].value.value === x &&
        result[1].status === "fulfilled" && result[1].value.done === false && result[1].value.value === x + 1n &&
        result[2].status === "rejected" && result[2].reason === x + 3n &&
        result[3].status === "fulfilled" && result[3].value.done === true && result[3].value.value === x + 5n;
}
