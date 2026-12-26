// Both halfway cases round to the adjacent value with an even significand.
export function tie(up: boolean): number {
    return up ? 9_007_199_254_740_995 : 9007199254740993;
}

function tie_ensures(up: boolean, result: number): boolean {
    return up ? result === 9007199254740996 : result === 9007199254740992;
}

export function decimalSum(): number {
    return /* decimal */ .1 + 2.0E-1;
}

function decimalSum_ensures(result: number): boolean {
    return result === 0.30000000000000004;
}

export function subnormal(): number {
    return 5e-324;
}

function subnormal_ensures(result: number): boolean {
    return result > 0 && result === 4.9406564584124654e-324;
}

export function negativeZero(): number {
    return -1e-9999999;
}

function negativeZero_ensures(result: number): boolean {
    return Object.is(result, -0);
}

export function overflow(): number {
    return 1e+9999999;
}

function overflow_ensures(result: number): boolean {
    return result > 0 && !Number.isFinite(result);
}

export function bases(): number {
    return 0xff;
}

function bases_ensures(result: number): boolean {
    return result === 0b1111_1111 && result === 0o377 && result === 255;
}
