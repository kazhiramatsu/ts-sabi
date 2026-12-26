// The initial endpoints are independent, including when low > high.
type Range = { readonly low: bigint; readonly high: bigint };

export function enclose(initial: Range, values: readonly bigint[]): Range {
    let bounds = initial;
    for (const x of values) {
        bounds = {
            low: x < bounds.low ? x : bounds.low,
            high: x > bounds.high ? x : bounds.high
        };
    }
    return bounds;
}

function enclose_ensures(initial: Range, values: readonly bigint[], result: Range): boolean {
    return result.low <= initial.low && result.high >= initial.high &&
        values.every(x => result.low <= x && x <= result.high) &&
        (result.low === initial.low || values.some(x => result.low === x)) &&
        (result.high === initial.high || values.some(x => result.high === x));
}
