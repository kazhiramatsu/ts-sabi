export function isText(x: string | number): x is string {
    return typeof x === "string";
}

export function isNumeric(x: string | bigint | number | null): x is number | bigint {
    return typeof x === "number" || typeof x === "bigint";
}

export function isPresent(x: null | symbol | undefined | boolean): x is boolean | symbol {
    return !(typeof x === "object") && typeof x !== "undefined";
}

export function isNull(x: string | null): x is null {
    return typeof x === "object";
}
