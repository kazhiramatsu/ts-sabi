type Row = { readonly debit: boolean; readonly magnitude: bigint };

const classify = (value: bigint): Row =>
    ({ debit: value < 0n, magnitude: value < 0n ? -value : value });

const classify_ensures = (value: bigint, result: Row): boolean =>
    result.magnitude >= 0n && result.debit === (value < 0n) &&
    (result.debit ? -result.magnitude : result.magnitude) === value;

export const ledger = (values: readonly bigint[]): readonly Row[] => values.map(classify);

const ledger_ensures = (values: readonly bigint[], result: readonly Row[]): boolean =>
    result.length === values.length && result.every((r, i) =>
        r.magnitude >= 0n && (r.debit ? -r.magnitude : r.magnitude) === values[i]);
