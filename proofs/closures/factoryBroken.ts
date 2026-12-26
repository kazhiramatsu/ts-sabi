function make(base: bigint): (this: bigint, a: bigint, b: bigint) => bigint {
    let total = base;
    return function (this: bigint, a: bigint, b: bigint): bigint {
        total += a;
        return this + total + b;
    };
}
export function use(x: bigint): bigint {
    const add = make(x);
    const left = add.bind(2n, 3n);
    const first = left.call(5n, 4n);
    const second = make(x).apply(7n, [8n, 9n]);
    return first + second;
}
function use_ensures(x: bigint, result: bigint): boolean {
    return result === 2n * x + 36n;
}
