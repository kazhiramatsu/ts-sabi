interface Bag {
    [key: string | symbol]: bigint;
}

export function copy(obj: Bag): Bag {
    return { ...obj };
}

function copy_ensures(obj: Bag, result: Bag): boolean {
    return Reflect.ownKeys(result).length >= Object.keys(obj).length;
}
