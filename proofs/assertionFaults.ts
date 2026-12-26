export function discard(x: string | undefined): string | undefined {
    return x!;
}
function discard_ensures(x: string | undefined, result: string | undefined): boolean {
    return result !== undefined;
}

export function reciprocal(x: bigint): bigint {
    return (1n / x) as bigint;
}
function reciprocal_ensures(x: bigint, result: bigint): boolean {
    return result === 1n / x;
}

export function altered(x: bigint): bigint {
    return <bigint>(x + 1n) satisfies bigint;
}
function altered_ensures(x: bigint, result: bigint): boolean {
    return result === x;
}


export function cast(x: string | undefined): string {
    return x!;
}
function cast_ensures(x: string | undefined, result: string): boolean {
    return true;
}

export function isPresent(x: bigint | null): boolean {
    return x! == null;
}
function isPresent_ensures(x: bigint | null, result: boolean): boolean {
    return result === (x !== null);
}
