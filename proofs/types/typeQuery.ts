export const mode = "safe" as const;
type mode = "type";
export type check_value = [typeof mode, "safe"];
export type check_alias = [mode, "type"];

const row = ["x", -3, true, 9n, null,] as const;
type Row = typeof row;
export type check_readonly = [Row, readonly ["x", -3, true, 9n, null]];
export type check_length = [Row["length"], 5];
export type check_element = [typeof row[number], "x" | -3 | true | 9n | null];
export type check_slot = [typeof row[1], -3];
const empty = [] as const;
export type check_empty = [typeof empty, readonly []];

type Echo<mode> = typeof mode;
export type check_local = [Echo<123>, "safe"];
const Uppercase = "ok" as const;
export type check_utility = [Uppercase<typeof Uppercase>, "OK"];
type Handler = (key: typeof mode) => typeof Uppercase;
export type check_parameter = [Parameters<Handler>[0], "safe"];
export type check_result = [ReturnType<Handler>, "ok"];

const colors = ["red", "blue"] as const;
type Tag<K extends typeof colors[number]> = K extends "red" ? typeof mode : 0;
export type Tag_ensures<K extends "red" | "blue"> = K extends "red" ? "safe" : 0;
