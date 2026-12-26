// The invariant says both that the result is a bound and that it came
// from the initial value or one of the strings in the processed prefix.
export function earliest(initial: string, names: readonly string[]): string {
    let best = initial;
    for (const name of names) {
        best = name < best ? name : best;
    }
    return best;
}

function earliest_ensures(initial: string, names: readonly string[], result: string): boolean {
    return result <= initial && names.every(name => result <= name) &&
        (result === initial || names.some(name => name === result));
}

export function joinLines(prefix: string, lines: readonly string[]): string {
    let output = prefix;
    for (const line of lines) {
        if (BigInt(output.length) + BigInt(line.length) + 1n > 9007199254740991n) continue;
        output = output + (line + "\n");
    }
    return output;
}

function joinLines_ensures(prefix: string, lines: readonly string[], result: string): boolean {
    let expected = prefix;
    for (const line of lines) {
        if (BigInt(expected.length) + BigInt(line.length) < 9007199254740991n) {
            expected = (expected + line) + "\n";
        }
    }
    return expected === result;
}

export function all(initial: boolean, flags: readonly boolean[]): boolean {
    let ok = initial;
    for (const flag of flags) {
        ok = ok && flag;
    }
    return ok;
}

function all_ensures(initial: boolean, flags: readonly boolean[], result: boolean): boolean {
    return result === (initial && flags.every(flag => flag));
}

// Swapping operands at each step is valid. Reassociating additions would
// change the rounding sequence and is not justified by this contract.
export function sum(initial: number, values: readonly number[]): number {
    let total = initial;
    for (const x of values) {
        total = x + total;
    }
    return total;
}

function sum_ensures(initial: number, values: readonly number[], result: number): boolean {
    let expected = initial;
    for (const x of values) {
        expected = expected + x;
    }
    return Object.is(result, expected);
}
