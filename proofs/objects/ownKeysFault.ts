interface Bag {
    [key: string | symbol]: bigint;
}

export function fault(obj: Bag): (string | symbol)[] {
    return Reflect.ownKeys(obj);
}

function fault_ensures(obj: Bag, result: (string | symbol)[]): boolean {
    return result.length === Object.keys(obj).length;
}
