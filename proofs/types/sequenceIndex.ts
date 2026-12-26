type Row = readonly ["start", 42 | undefined, true];
type Other = [false, "end"];
type Values = readonly (bigint | undefined)[];

export type check_slot = [Row[1], 42 | undefined];
export type check_named = [Row["0" | "2"], "start" | true];
export type check_all = [Row[number], "start" | 42 | undefined | true];
export type check_length = [Row["length"], 3];
export type check_empty = [(readonly [])[number], never];
export type check_implicit = [Row[never], Row[number]];
export type check_text = ["ab"[never], string];
export type check_size = ["ab"["length"], number];
export type check_object = [{ x: 1 }[never], never];
export type check_bottom = [never[number], never];
export type check_array = [Values[120], bigint | undefined];
export type check_arrayKey = [Values["4294967295"], bigint | undefined];
export type check_arity = [Values["length"], number];
export type check_join = [(Row | Other)[0], "start" | false];
export type check_lengths = [(Row | Other)["length"], 2 | 3];
export type check_mixed = [(Values | Other)[1], bigint | undefined | "end"];
export type check_keys = [Other[1 | "length"], "end" | 2];

type At<K extends 0 | 1 | 2> = Row[K];
export type At_ensures<K extends 0 | 1 | 2> =
    [K] extends [never] ? Row[number] :
    K extends 0 ? "start" : K extends 1 ? 42 | undefined : true;
