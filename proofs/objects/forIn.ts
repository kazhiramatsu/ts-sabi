interface Bag {
    readonly [key: string]: bigint;
}

export function digits(obj: Bag): bigint {
    let acc = 0n;
    for (const key in obj) {
        acc = acc * 10n + obj[key];
    }
    return acc;
}
