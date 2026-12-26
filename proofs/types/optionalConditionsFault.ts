type Left = { x?: 1 };
type Right = { y?: 2 };
type Probe<T extends Left> = T extends Right ? true : false;
type Tagged = { id: 1; note?: string };
type Choice = { id: 1 } | { id: 2 };

export type check_disjoint = [Probe<Left>, true];
export type check_bridge = [Probe<{}>, false];
export type check_extract = [Extract<Choice, Tagged>["id"], 2];
export type check_exclude = [Exclude<Choice, Tagged>["id"], 2];
export type check_keys = [keyof Exclude<Left | {}, Right>, never];

type Each<T> = T extends Tagged ? "yes" : "no";
type Single<T> = Each<{ id: T }>;
export type Single_ensures<T extends 1 | 2> = T extends 1 ? "yes" : "no";
