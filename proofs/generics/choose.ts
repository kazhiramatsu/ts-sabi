export function coalesce<T, U>(x: T | undefined, y: U): T | U {
    return x ?? y;
}

export function takeBig<T extends bigint | string, U>(x: T, y: U): (T & bigint) | U {
    if (typeof x === "bigint") {
        return x;
    }
    return y;
}

export function firstTruthy<T, U>(x: T, y: U): T | U {
    return x || y;
}

export function both<T extends object, U extends object>(x: T, y: U): U {
    return x && y;
}

export function choose<T, U>(x: T, y: U): T | U {
    return x && typeof y !== "undefined" ? y : x;
}
