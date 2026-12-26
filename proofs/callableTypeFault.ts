type Select = (flag: boolean, offset: bigint) => bigint;
type Offset = Parameters<Select>[1];
export function positive(x: Offset): ReturnType<Select> {
    return x;
}
function positive_ensures(x: bigint, result: bigint): boolean {
    return result > 0n;
}
