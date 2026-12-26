type Point = { readonly x: bigint; readonly y: bigint };
type Sample = { readonly y: bigint; readonly id: string; readonly x: bigint };

function offset(p: Point): bigint {
    return p.x - p.y;
}

function offset_ensures(p: Point, result: bigint): boolean {
    return result + p.y === p.x;
}

export function measure(sample: Sample): bigint {
    return offset(sample);
}

function measure_ensures(sample: Sample, result: bigint): boolean {
    return result === sample.x - sample.y;
}

export function point(sample: Sample): Point {
    return sample;
}

function point_ensures(sample: Sample, result: Point): boolean {
    return result.y === sample.y && result.x === sample.x;
}

type Receipt =
    | { readonly kind: "fee"; readonly amount: bigint; readonly paid: true }
    | { readonly kind: "refund"; readonly amount: bigint; readonly paid: false; readonly id: string };
type Summary = { readonly paid: boolean; readonly kind: string; readonly amount: bigint };

export function summarize(receipt: Receipt): Summary {
    return receipt;
}

function summarize_ensures(receipt: Receipt, result: Summary): boolean {
    return result.kind === receipt.kind && result.amount === receipt.amount &&
        result.paid === (receipt.kind === "fee");
}
