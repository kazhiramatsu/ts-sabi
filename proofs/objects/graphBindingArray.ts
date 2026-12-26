export function exchange(x: bigint): bigint {
    const a = [x, x + 1n];
    const b = [2n * x, x - 3n];
    let current = a;
    current[0] += 7n;
    const old = current;
    current = b;
    const prior = current[0];
    Object.assign(current, old);
    old[1] += prior;
    return current !== old ? old[1] + current[0] + prior : 0n;
}

function exchange_ensures(x: bigint, result: bigint): boolean {
    return result === 6n * x + 8n;
}
