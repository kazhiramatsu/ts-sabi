function make(this: bigint, x: bigint): (y: bigint) => bigint {
    return (y: bigint) => this + x + y;
}
export function use(x: bigint): bigint {
    const add = make.call(4n, x);
    return add.call(20n, 3n);
}
function use_ensures(x: bigint, result: bigint): boolean {
    return result === x + 7n;
}
