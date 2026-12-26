type End<T> = T extends ReadonlyArray<infer U> ? U : boolean;
type Amounts = readonly bigint[];

export function positive(x: End<Amounts>): End<string> {
    return x >= 0n;
}
function positive_ensures(x: bigint, result: boolean): boolean {
    return result === (x > 0n);
}
