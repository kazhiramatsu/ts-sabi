export function recover(x: bigint): bigint {
    let total = x;
    try {
        if (x < 0n) throw x;
        return total;
    } catch (error) {
        if (error === x) total = -total;
        else throw error;
    } finally {
        total++;
        if (x === 0n) return total;
    }
    return total;
}

function recover_ensures(x: bigint, result: bigint): boolean {
    return x > 0n ? result === x : result === 1n - x;
}
