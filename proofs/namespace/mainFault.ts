namespace Scale {
    export function twice(n: bigint): bigint {
        return n + n;
    }

    function twice_ensures(n: bigint, out: bigint): boolean {
        return out === 2n * n;
    }
}

export function main(): bigint {
    return Scale.twice(20n);
}

function main_ensures(result: bigint): boolean {
    return result === 42n;
}
