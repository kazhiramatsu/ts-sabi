interface Bag {
    [key: string | symbol]: bigint | undefined;
}

export function remove(target: Bag, key: string | symbol): boolean {
    return Reflect.deleteProperty(target, key);
}
