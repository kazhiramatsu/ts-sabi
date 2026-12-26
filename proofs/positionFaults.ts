function unchecked(xs: readonly bigint[], ys: readonly bigint[]): readonly bigint[] {
    return xs.map((x, i) => x + ys[i]);
}

function unchecked_ensures(xs: readonly bigint[], ys: readonly bigint[], result: readonly bigint[]): boolean {
    return result.length === xs.length;
}

function oneBased(xs: readonly boolean[]): readonly bigint[] {
    return xs.map((x, i) => BigInt(i) + 1n);
}

function oneBased_ensures(xs: readonly boolean[], result: readonly bigint[]): boolean {
    return xs.length === result.length && xs.every((x, i) => BigInt(i) === result[i]);
}

function first(xs: readonly bigint[]): bigint | undefined {
    return xs.find((x, i) => 1n / BigInt(i) === x);
}

function first_ensures(xs: readonly bigint[], result: bigint | undefined): boolean {
    return true;
}

function echo(xs: readonly bigint[]): readonly bigint[] {
    return xs.filter((x, i) => i >= 0);
}

function echo_ensures(xs: readonly bigint[], result: readonly bigint[]): boolean {
    return result.every((x, i) => 1n % BigInt(i) === x);
}
