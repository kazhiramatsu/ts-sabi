interface Bag {
    [key: string | symbol]: bigint;
}

export function inheritedKeys(obj: Bag): string[] {
    const keys: string[] = [];
    for (const key in obj) {
        keys.push(key);
    }
    return keys;
}

function inheritedKeys_ensures(obj: Bag, result: string[]): boolean {
    return result.length >= Object.keys(obj).length;
}
