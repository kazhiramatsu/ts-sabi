type Base = { id: 1 };
type Other = { message: "other" };
type Tagged = { id: 1; note?: string };
type Left = { x?: 1 };
type Right = { y?: 2 };
type Test<T> = T extends Tagged ? "yes" : "no";
type Whole<T> = [T] extends [Tagged] ? "yes" : "no";
type View<T extends Tagged> = keyof T;
type Keys<T> = T extends Tagged ? keyof T : never;
type Chain<T extends Left> = T extends Right ? true : false;

export type check_closed = [Base extends Tagged ? true : false, true];
export type check_each = [Test<Base | Other>, "yes" | "no"];
export type check_whole = [Whole<Base>, "yes"];
export type check_never = [Whole<never>, "yes"];
export type check_empty = [Test<never>, never];
export type check_extract = [Extract<Base | Other, Tagged>, Base];
export type check_exclude = [Exclude<Base | Other, Tagged>, Other];
export type check_saved = [View<Base>, "id"];
export type check_keys = [Keys<Base | Other>, "id"];
export type check_bridge = [Chain<{}>, true];
export type check_disjoint = [Chain<Left>, false];
export type check_overlap = [Chain<{ x?: 1; y?: 2 }>, true];
export type check_partition = [keyof Exclude<Left | {}, Right>, "x"];

type Selected<T> = [Extract<{ id: T }, Tagged>] extends [never] ? false : true;
export type Selected_ensures<T extends 1 | 2 | undefined> = [T] extends [1] ? true : false;

type Shares<K extends "x" | "y"> =
    [Partial<Record<K, 1>>] extends [{ x?: number; other?: 2 }] ? true : false;
export type Shares_ensures<K extends "x" | "y"> =
    [K] extends [never] ? true : ["x"] extends [K] ? true : false;
