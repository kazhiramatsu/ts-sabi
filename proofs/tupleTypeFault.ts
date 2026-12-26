type Args = readonly [id: bigint, tag?: string, ...options: boolean[]];
export function labeled(tag: Args[1]): boolean {
    return tag !== undefined;
}
function labeled_ensures(tag: Args[1], result: boolean): boolean {
    return result;
}
