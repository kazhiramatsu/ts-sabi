interface Bag {
    [key: string | symbol]: bigint;
}

export function ownKeys(obj: Bag): (string | symbol)[] {
    return Reflect.ownKeys(obj);
}

function ownKeys_ensures(obj: Bag, result: (string | symbol)[]): boolean {
    return result.length >= Object.keys(obj).length;
}
