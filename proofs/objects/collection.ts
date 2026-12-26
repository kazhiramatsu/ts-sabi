interface Bag {
    [key: string | symbol]: bigint;
}

export function collect(obj: Bag): string[] {
    return Object.keys(obj);
}
