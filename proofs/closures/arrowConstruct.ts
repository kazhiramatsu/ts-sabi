export function use(x: bigint): bigint {
    let hits = 0n;
    const arrow = (v: bigint) => v + x;
    const args = {
        get length() {
            hits += 1n;
            return 1;
        },
        0: x
    };
    try {
        Reflect.construct(arrow, args);
        return 0n;
    } catch {
        return x + hits;
    }
}
function use_ensures(x: bigint, result: bigint): boolean {
    return result === x;
}
