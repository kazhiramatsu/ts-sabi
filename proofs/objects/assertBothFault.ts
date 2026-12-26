function isText(x: string | number | null): x is string {
    return x !== null;
}

export function assertText(x: string | number | null): asserts x is string {
    if (!isText(x)) {
        throw "not text";
    }
}
