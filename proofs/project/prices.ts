export { addTax, discount };

const discount = (x: bigint): bigint => x - 2n;
function discount_ensures(x: bigint, result: bigint): boolean {
    return result + 2n === x;
}

function addTax(x: bigint): bigint {
    return x + 3n;
}
function addTax_ensures(x: bigint, result: bigint): boolean {
    return result - 3n === x;
}
