interface Bag {
    [key: string | symbol]: bigint;
}

export function values(obj: Bag): bigint[] {
    return Object.values(obj);
}

function values_ensures(obj: Bag, result: bigint[]): boolean {
    return result.length === Object.keys(obj).length;
}
