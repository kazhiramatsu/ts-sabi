type Change =
    | { readonly kind: "credit"; readonly amount: bigint }
    | { readonly kind: "debit"; readonly amount: bigint }
    | { readonly kind: "reset" };

export function apply(balance: bigint, event: Change): bigint {
    switch (event.kind) {
        case "credit": return balance + event.amount;
        case "debit": return balance - event.amount;
        case "reset": return 0n;
    }
}

function apply_ensures(before: bigint, event: Change, after: bigint): boolean {
    if (event.kind === "reset") return after === 0n;
    if (event.kind === "credit") return after - before === event.amount;
    return before - after === event.amount;
}

// Two changes must preserve the order of resets and ordinary deltas.
export function applyPair(balance: bigint, first: Change, second: Change): bigint {
    const intermediate = apply(balance, first);
    return apply(intermediate, second);
}

function applyPair_ensures(before: bigint, a: Change, b: Change, after: bigint): boolean {
    if (b.kind === "reset") return after === 0n;
    const base = a.kind === "reset" ? 0n : before;
    const deltaA = a.kind === "reset" ? 0n : a.kind === "credit" ? a.amount : -a.amount;
    const deltaB = b.kind === "credit" ? b.amount : -b.amount;
    return after - base === deltaA + deltaB;
}

// The verifier proves this by induction, with no upper bound on list length.
export function applyAll(initial: bigint, changes: readonly Change[]): bigint {
    let balance = initial;
    for (const event of changes) {
        balance = apply(balance, event);
    }
    return balance;
}

function applyAll_ensures(initial: bigint, changes: readonly Change[], result: bigint): boolean {
    let expected = initial;
    for (const event of changes) {
        expected = event.kind === "reset" ? 0n :
            expected + (event.kind === "credit" ? event.amount : -event.amount);
    }
    return result === expected;
}
