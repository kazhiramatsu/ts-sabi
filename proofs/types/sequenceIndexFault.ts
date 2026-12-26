type Row = readonly ["left", 2];

export type check_slot = [Row[0], "right"];
export type check_bounds = [Row["length"], number];
export type check_array = [bigint[][number], bigint | undefined];
export type check_never = [Row[never], never];
export type check_named = [Row["1"], 2];

type Column<K extends 0 | 1> = Row[K];
export type Column_ensures<K extends 0 | 1> =
    [K] extends [never] ? Row[number] : K extends 0 ? "left" : 1;
