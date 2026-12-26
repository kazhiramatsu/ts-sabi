export function dispatch(x: bigint): bigint {
    let y = 0n;
    switch (x) {
        case 0n:
            y = 2n;
        default:
            y += 3n;
        case 1n:
            y += 5n;
            break;
        case 2n:
            y = 7n;
    }
    return y;
}

function dispatch_ensures(x: bigint, result: bigint): boolean {
    return x === 0n ? result === 10n : (x === 1n ? result === 5n : (x === 2n ? result === 7n : result === 8n));
}
