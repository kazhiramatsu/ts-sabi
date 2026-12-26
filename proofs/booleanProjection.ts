type Input = { readonly paid: boolean; readonly amount: bigint; readonly note: string };
type Receipt = { readonly paid: true; readonly amount: bigint; readonly note: string } |
               { readonly paid: false; readonly amount: bigint };

export function summary(x: Input): Receipt {
    return x;
}

function summary_ensures(x: Input, result: Receipt): boolean {
    return result.paid === x.paid && x.amount === result.amount &&
        (!result.paid || result.note === x.note);
}

type Amount = { readonly amount: bigint };

// The intermediate choice of a variant cannot change the amount.
export function total(x: Input): Amount {
    return summary(x);
}

function total_ensures(x: Input, result: Amount): boolean {
    return result.amount === x.amount;
}

export function directTotal(x: Input): Amount {
    return x;
}

function directTotal_ensures(x: Input, result: Amount): boolean {
    return result.amount === x.amount;
}
