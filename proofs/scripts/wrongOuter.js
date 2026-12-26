function wrongOuter(x) {
    let value = x;
    const box = { __proto__: null, value: 2n * x + 1n, [Symbol.unscopables]: { __proto__: null, value: false } };
    with (box) {
        value = value - 2n;
    }
    return value + box.value;
}

function wrongOuter_ensures(x, result) {
    return result === 2n * x - 1n;
}
