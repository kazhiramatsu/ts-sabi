// Each wrong function has a different witness. A proof of a contract
// includes safe evaluation of the implementation and the specification.
type Maybe = bigint | null | undefined;

function defaulted(x: Maybe): bigint {
    return x || 7n;
}

function defaulted_ensures(x: Maybe, result: bigint): boolean {
    return result === (x ?? 7n);
}

function first(xs: readonly bigint[]): bigint {
    return xs[0];
}

function first_ensures(xs: readonly bigint[], result: bigint): boolean {
    return xs.length === 0 || result === xs[0];
}

function safeFirst(xs: readonly bigint[]): bigint {
    return xs.at(0) ?? 0n;
}

function safeFirst_ensures(xs: readonly bigint[], result: bigint): boolean {
    return xs[0] === result;
}

function containsNaN(xs: readonly number[]): boolean {
    return xs.includes(0 / 0);
}

function containsNaN_ensures(xs: readonly number[], result: boolean): boolean {
    return result === (xs.indexOf(0 / 0) >= 0);
}

function eagerInitializer(x: bigint): bigint {
    const unused: { readonly quotient: bigint } = { quotient: 8n / x };
    return x;
}

function eagerInitializer_ensures(x: bigint, result: bigint): boolean {
    return result === x;
}
