function inherited(x) {
    let value = x;
    const box = { __proto__: { __proto__: null, value: 2n * x + 1n } };
    with (box) {
        value = value + 3n;
        value = 2n * value;
    }
    return value + box.value;
}

function inherited_ensures(x, result) {
    return result === 5n * x + 8n;
}
