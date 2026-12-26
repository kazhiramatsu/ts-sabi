// Both compilers accept these declarations. Neither predicate is exact.
function wrongPositive(x: string | number): x is number {
    return typeof x === "string";
}

function wrongNegative(x: number | undefined): x is number {
    return false;
}
