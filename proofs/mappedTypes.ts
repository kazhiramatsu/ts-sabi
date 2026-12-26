interface Entry {
    readonly id: bigint;
    readonly label: string;
    readonly active: boolean;
}

type Replica = { readonly [P in keyof Entry]: Entry[P] };
type Weights = { [P in "x" | "y"]: bigint };
type Flags = Record<keyof Entry, boolean>;
type Summary = Pick<Entry, "id" | "label">;
type WithoutActive = Omit<Entry, "active">;

export function label(x: Replica): string {
    return x.label;
}
function label_ensures(x: Readonly<Entry>, result: string): boolean {
    return result === x.label;
}

export function cost(w: Weights): bigint {
    return w.x + 3n * w.y;
}
function cost_ensures(w: Record<"x" | "y", bigint>, result: bigint): boolean {
    return result - w.x === w.y * 3n;
}

export function entryId(row: WithoutActive): bigint {
    return row.id;
}
function entryId_ensures(row: Summary, result: bigint): boolean {
    return result === row.id;
}

export function all(f: Flags): boolean {
    return f.label && f.active && f.id;
}
function all_ensures(f: Required<Flags>, result: boolean): boolean {
    return result === (f.id && f.label && f.active);
}
