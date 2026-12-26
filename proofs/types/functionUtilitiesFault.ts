type F = (id: 1, verbose: boolean) => "ok";

export type check_order = [Parameters<F>, [boolean, 1]];
export type check_readonly = [Parameters<F>, readonly [1, boolean]];
export type check_r = [ReturnType<F>, "ok" | "missing"];
export type check_count = [Parameters<F>["length"], 1];
export type check_second = [Parameters<F>[1], boolean];

type Result = ReturnType<F>;
export type Result_ensures = "missing";
