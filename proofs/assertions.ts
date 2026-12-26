export function twice(x: bigint, y: bigint): bigint {
    return ((x + y) as bigint) * (2n as const);
}
function twice_ensures(x: bigint, y: bigint, result: bigint): boolean {
    return result === 2n * (x + y);
}

export function prefix(x: bigint): bigint {
    return <bigint>-x + 1n;
}
function prefix_ensures(x: bigint, result: bigint): boolean {
    return result === 1n - x;
}

export function check(x: boolean): boolean {
    return !x! satisfies boolean;
}
function check_ensures(x: boolean, result: boolean): boolean {
    return result !== x;
}

export function erase(x: string | undefined): string | undefined {
    return x!;
}
function erase_ensures(x: string | undefined, result: string | undefined): boolean {
    return result === x;
}

export function keep(x: bigint): bigint {
    return x as unknown as bigint;
}
function keep_ensures(x: bigint, result: bigint): boolean {
    return result === (x satisfies bigint);
}
