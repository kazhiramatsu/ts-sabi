export function includesNull(x: unknown): x is object {
    return typeof x === "object" || typeof x === "function";
}

export function missesFunctions(x: unknown): x is object {
    return typeof x === "object" && x !== null;
}

export function missesEmpty(x: string | undefined): x is string {
    return !!x;
}

export function missesNaN(x: unknown): x is number {
    return typeof x === "number" && x === x;
}

export function missesNegativeZero(x: unknown): x is 0 {
    return Object.is(x, 0);
}

export function missesInfinity(x: unknown): x is number {
    return Number.isFinite(x) || Number.isNaN(x);
}

export function includesZero(x: unknown): x is false {
    return x === false || x === 0;
}

export function present(x: unknown): x is {} {
    return x != null;
}
