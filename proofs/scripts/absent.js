function absent(x) {
    let value = x;
    const box = { __proto__: null };
    with (box) {
        value = 1n - 2n * value;
    }
    return value;
}

function absent_ensures(x, result) {
    return result === 1n - 2n * x;
}
