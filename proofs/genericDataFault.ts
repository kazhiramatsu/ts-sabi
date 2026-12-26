type Entry<Key, Value> = { readonly key: Key; readonly value: Value };

export function readEntry(p: Entry<bigint, bigint>): bigint {
    return p.key;
}
function readEntry_ensures(p: Entry<bigint, bigint>, result: bigint): boolean {
    return result === p.value;
}
