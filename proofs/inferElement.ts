type ElementOf<T> = T extends readonly (infer U)[] ? U : never;
type Unwrap<T> = T extends ReadonlyArray<infer T> ? T : T;
type Numbers = readonly bigint[];
type Amount = ElementOf<Numbers>;
type Coord = { readonly x: bigint; readonly y: bigint };
type Coordinates = readonly Coord[];
type Position = Coordinates extends readonly (infer Point)[] ? Point : never;

export function sum(x: Amount, y: ElementOf<readonly bigint[]>): Amount {
    return x + y;
}
function sum_ensures(x: bigint, y: bigint, result: bigint): boolean {
    return result === y + x;
}

export function horizontal(point: Position): ElementOf<Numbers> {
    return point.x;
}
function horizontal_ensures(point: Coord, result: bigint): boolean {
    return point.x === result;
}

export function identity(x: Unwrap<string>): Unwrap<readonly string[]> {
    return x;
}
function identity_ensures(x: string, result: string): boolean {
    return result === x;
}
