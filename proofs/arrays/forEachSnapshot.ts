export function snapshot(xs: readonly bigint[], value: bigint, i: number): (bigint | undefined)[] {
    const out: (bigint | undefined)[] = [...xs];
    out.length = 2;
    out[0] = value;
    delete out[1];
    out.forEach((x, j) => {
        if (j === 0) {
            out[1] = undefined;
        }
        if (j === 1) {
            out[2] = value;
        }
        if (j === 2) {
            out[3] = 8n;
        }
    });
    return out;
}

function snapshot_ensures(xs: readonly bigint[], value: bigint, i: number, result: (bigint | undefined)[]): boolean {
    return result.length === 3 &&
        Object.hasOwn(result, i) === (i === 0 || i === 1 || i === 2) &&
        result[i] === (i === 0 || i === 2 ? value : undefined);
}
