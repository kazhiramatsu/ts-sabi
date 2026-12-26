export function isText(x: unknown): x is string {
    return typeof x === "string";
}

export function isObject(x: unknown): x is object {
    return (typeof x === "object" && x !== null) || typeof x === "function";
}

export function isPresent(x: unknown): x is {} {
    return x != null;
}

export function isAbsent(x: unknown): x is null | undefined {
    return x === null || x === undefined;
}

export function isScalar(x: unknown): x is string | number | bigint | boolean | symbol {
    if (x == null) return false;
    return typeof x !== "object" && typeof x !== "function";
}

export function isZero(x: unknown): x is 0 | 0n {
    return x === -0 || x === 0n;
}

export function isEmpty(x: string | null): x is "" {
    if (x) return false;
    return x !== null;
}

export function isTrue(x: boolean | undefined): x is true {
    return !!x;
}

export function isNumber(x: unknown): x is number {
    if (Number.isNaN(x)) return true;
    return typeof x === "number" && x === x;
}

export function isEitherZero(x: unknown): x is 0 {
    return Object.is(x, -0) || Object.is(x, 0);
}

export function neverCalled(x: never): x is never {
    return false;
}
