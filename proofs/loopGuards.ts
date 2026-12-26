// The first amount also determines the upfront deposit. Both guards
// run before evaluating the deposit or the per-job shares.
export function splitWithDeposit(xs: readonly bigint[], jobs: bigint): bigint {
    if (xs.length === 0) return 0n;
    if (jobs === 0n) return 0n;
    let total = xs[0] / jobs;
    for (const amount of xs) {
        total += amount / jobs;
    }
    return total;
}

function splitWithDeposit_ensures(xs: readonly bigint[], jobs: bigint, result: bigint): boolean {
    if (jobs === 0n || xs.length === 0) return result === 0n;
    return result === xs.reduce((sum, x) => sum + x / jobs, xs[0] / jobs);
}

// Read the index as a number and return a test of the final state.
export function aligned(xs: readonly number[]): boolean {
    let mismatch = false;
    for (let i = 0; i < xs.length; i++) {
        mismatch ||= !Object.is(xs[i], i);
    }
    return !mismatch;
}

function aligned_ensures(xs: readonly number[], result: boolean): boolean {
    return result === xs.every((x, i) => Object.is(x, i));
}
