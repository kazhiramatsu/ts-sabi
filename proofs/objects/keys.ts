interface Bag {
    [key: string | symbol]: bigint;
}

export function keys(obj: Bag): string[] {
    return Object.keys(obj);
}

function keys_ensures(obj: Bag, result: string[]): boolean {
    return Object.keys(obj).length === 0 ? result.length === 0 : result.length > 0;
}
