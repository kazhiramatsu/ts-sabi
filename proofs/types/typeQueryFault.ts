const mode = "safe" as const;
const row = ["left", "right"] as const;
export type check_widening = [typeof mode, string];
export type check_mutable = [typeof row, ["left", "right"]];
export type check_slot = [typeof row[0], "right"];
export type check_length = [typeof row["length"], 1];
export type check_last = [typeof row[1], "right"];
export type check_element = [typeof row[number], "left"];
