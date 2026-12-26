function blocked(x) {
    let value = x;
    const box = { __proto__: { __proto__: null, value: x - 4n }, value: 2n * x + 1n, [Symbol.unscopables]: { __proto__: null, value: true } };
    with (box) {
        value = value + 3n;
        value = 2n * value;
    }
    return value + box.value;
}

function blocked_ensures(x, result) {
    return result === 4n * x + 7n;
}
