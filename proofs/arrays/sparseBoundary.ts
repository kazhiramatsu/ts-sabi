export function boundary(xs: readonly bigint[], value: bigint, i: number): (bigint | undefined)[] {
    const out: (bigint | undefined)[] = [...xs];
    out[4294967295] = value;
    out.length = 0;
    return out;
}

function boundary_ensures(xs: readonly bigint[], value: bigint, i: number, result: (bigint | undefined)[]): boolean {
    return result.length === 0 &&
        Object.hasOwn(result, i) === (i === 4294967295) &&
        result[i] === (i === 4294967295 ? value : undefined);
}
