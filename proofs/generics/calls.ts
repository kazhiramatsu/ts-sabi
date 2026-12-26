export function twice<A>(first: A): A {
    return wrap(first);
}

export function identity<T>(x: T): T {
    return x;
}

export function wrap<U>(value: U): U {
    return identity(value);
}

export function asBig<T extends string | bigint>(x: T): (T & bigint) | null {
    if (typeof x === "bigint") {
        return x;
    }
    return null;
}

export function forwarded<K extends bigint>(value: K): bigint | null {
    return asBig(value);
}
