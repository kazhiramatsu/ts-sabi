// Equal integer magnitudes well beyond the exact range of binary64.
export function offset(x: bigint): bigint {
    return (x + 0x1_0000_0000_0000_0001n) - 0b1n;
}

function offset_ensures(x: bigint, r: bigint): boolean {
    return r === x + 18_446_744_073_709_551_616n;
}

function count(n: bigint): bigint {
    if (n <= 0o0n) return 0x0n;
    return count(n - 0X01n) + 0b0_001n;
}

function count_ensures(n: bigint, r: bigint): boolean {
    return r === (n <= 0n ? 0n : n);
}

const hex = (): bigint => -0xdead_beefn;
const hex_ensures = (r: bigint): boolean => r === -0o33653337357n;
