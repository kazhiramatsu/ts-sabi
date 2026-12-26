export interface Horizontal {
    readonly x: bigint;
}

interface Vertical {
    readonly y: bigint;
}

export interface Offset extends Horizontal, Vertical {
    readonly invert: boolean;
}

interface Position extends Horizontal, Vertical {}

export function apply(p: Offset): bigint {
    if (p.invert) return p.x - p.y;
    return p.x + p.y;
}
function apply_ensures(p: Offset, result: bigint): boolean {
    return p.invert ? result + p.y === p.x : result - p.y === p.x;
}

export function translate(p: Position, shift: bigint): Position {
    return { y: p.y - shift, x: p.x + shift };
}
function translate_ensures(p: Position, shift: bigint, result: Position): boolean {
    return result.x + result.y === p.x + p.y && result.x - p.x === shift;
}
