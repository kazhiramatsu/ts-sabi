// Indexing is safe here. It is the body that may fail.
function divide(xs: readonly bigint[]): bigint {
    let result = 1n;
    for (let i = 0; i < xs.length; i++) {
        result /= xs[i];
    }
    return result;
}

function divide_ensures(xs: readonly bigint[], result: bigint): boolean {
    return true;
}

function sales(initial: bigint, values: readonly bigint[]): bigint {
    let amount = initial;
    for (let i = 0; i < values.length; ++i) {
        amount += values[i];
    }
    return amount;
}

function sales_ensures(initial: bigint, values: readonly bigint[], result: bigint): boolean {
    let expected = initial;
    for (let j = 0; j < values.length; j += 1) {
        expected -= values[j];
    }
    return expected === result;
}
