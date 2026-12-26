// Each arrow closes over the function's arguments. No named helper is
// needed for the element transformation or its independent contract.
export function translate(delta: bigint, xs: readonly bigint[]): readonly bigint[] {
    return xs.map(x => x + delta);
}

function translate_ensures(delta: bigint, xs: readonly bigint[], result: readonly bigint[]): boolean {
    return result.length === xs.length && xs.every((x, i) => result[i] - delta === x);
}

export function bounded(low: bigint, xs: readonly bigint[]): readonly bigint[] {
    return xs.filter(x => x >= low);
}

function bounded_ensures(low: bigint, xs: readonly bigint[], result: readonly bigint[]): boolean {
    const allowed = xs.filter(x => low <= x);
    return result.length === allowed.length && allowed.every((x, i) => result[i] === x);
}

export function signs(xs: readonly bigint[]): readonly boolean[] {
    return xs.map(x => x > 0n);
}

function signs_ensures(xs: readonly bigint[], result: readonly boolean[]): boolean {
    return result.length === xs.length && xs.every((x, i) => result[i] === (x >= 1n));
}

export function gap(low: bigint, xs: readonly bigint[]): readonly bigint[] {
    return xs.filter(x => x >= low).map(x => x - low);
}

function gap_ensures(low: bigint, xs: readonly bigint[], result: readonly bigint[]): boolean {
    const accepted = xs.filter(x => low <= x);
    return result.length === accepted.length && accepted.every((x, i) => result[i] + low === x);
}

export function sizes(xs: readonly string[]): readonly bigint[] {
    return xs.map(x => BigInt(x.length));
}

function sizes_ensures(xs: readonly string[], result: readonly bigint[]): boolean {
    return result.length === xs.length && xs.every((x, i) => result[i] === BigInt(x.length));
}
