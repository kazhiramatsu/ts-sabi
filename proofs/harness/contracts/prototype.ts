export function use(x: bigint): bigint {
    const o = { value: x };
    Object.setPrototypeOf(o, null);
    return o.value;
}
function use_ensures(x: bigint, result: bigint): boolean { return result === x; }
