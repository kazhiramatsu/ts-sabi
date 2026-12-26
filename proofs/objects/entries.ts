interface Bag {
    [key: string | symbol]: bigint;
}

export function entries(obj: Bag): [string, bigint][] {
    return Object.entries(obj);
}

function entries_ensures(obj: Bag, result: [string, bigint][]): boolean {
    return result.length <= Reflect.ownKeys(obj).length;
}
