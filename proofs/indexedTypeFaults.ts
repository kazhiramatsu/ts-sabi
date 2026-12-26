type Point = { readonly x: bigint; readonly y: bigint };
type Axis = keyof Point;
type Coordinate = Point[keyof Point];

export function horizontal(axis: Axis): boolean {
    return axis === "x";
}
function horizontal_ensures(axis: "x" | "y", result: boolean): boolean {
    return result;
}

export function wrong(p: Point): Coordinate {
    return p.x;
}
function wrong_ensures(p: Point, result: Point["y"]): boolean {
    return result === p.y;
}
