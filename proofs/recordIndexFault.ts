type Axis = "x" | "y";
type Point = Record<Axis, bigint>;

export function chosen(p: Point, k: keyof Point): Point[Axis] {
    return p[k];
}
function chosen_ensures(p: Point, k: Axis, result: bigint): boolean {
    return result === p.x;
}
