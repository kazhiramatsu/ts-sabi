export async function arrayFold(xs: readonly bigint[], scale: bigint): Promise<bigint> {
    let total: bigint = scale;
    for await (const x of xs) {
        total = total + x * scale;
    }
    return total;
}

function arrayFold_ensures(xs: readonly bigint[], factor: bigint, result: bigint): boolean {
    return result === xs.reduce((a, v) => factor * v + a, factor);
}
