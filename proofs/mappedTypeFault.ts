type Coordinates = { readonly [P in "x" | "y"]: bigint };

export function swapped(p: Coordinates): bigint {
    return p.y;
}
function swapped_ensures(p: Record<"x" | "y", bigint>, result: bigint): boolean {
    return result === p.x;
}
