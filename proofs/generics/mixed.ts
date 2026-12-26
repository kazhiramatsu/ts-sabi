export function id<T>(value: T): T {
    return value;
}

export function coalesce<T, U>(x: T | undefined, y: U): T | U {
    return x ?? y;
}

export function asBig<T extends string | bigint>(x: T): (T & bigint) | null {
    if (typeof x === "bigint") {
        return x;
    }
    return null;
}

export function choose<T, U>(x: T, y: U): T | U {
    if (x && typeof y !== "undefined") {
        return y;
    }
    return x;
}
