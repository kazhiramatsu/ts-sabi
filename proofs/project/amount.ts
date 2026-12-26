// Shared by both price calculations. The alias stays in this file.
type Amount = bigint;

export function magnitude(x: Amount): Amount {
    return x < 0n ? -x : x;
}

function magnitude_ensures(x: Amount, r: Amount): boolean {
    return r >= 0n && (r === x || r === -x);
}
