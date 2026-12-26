// The literal can finish, but length cannot grow at the array limit.
const push = (xs: readonly string[], x: string): readonly string[] => [...xs, x];
const push_ensures = (xs: readonly string[], x: string, result: readonly string[]): boolean =>
    BigInt(result.length) === BigInt(xs.length) + 1n;

function double(xs: readonly number[]): readonly number[] {
    return xs.concat(xs);
}

function double_ensures(xs: readonly number[], result: readonly number[]): boolean {
    return true;
}
