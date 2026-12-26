type Entry = { readonly flag: boolean };
type Add = (amount: bigint, offset: bigint) => bigint;
interface Refine { (enabled: boolean): boolean; }
type Make = new (enabled: boolean) => Entry;
interface Factory { new (enabled: boolean): Entry; }
type Increment = typeof inc;
type First = Parameters<typeof inc>[0];
type Next = ReturnType<typeof inc>;

export function inc(x: bigint): bigint {
    return x + 1n;
}
function inc_ensures(x: bigint, result: bigint): boolean {
    return result - x === 1n;
}

export function add(x: First, y: Parameters<Add>[1]): ReturnType<Add> {
    return x + y;
}
function add_ensures(x: Parameters<Increment>[0], y: bigint, result: Next): boolean {
    return result === y + x;
}

export function flip(x: Parameters<Refine>[0]): ReturnType<Refine> {
    return !x;
}
function flip_ensures(x: boolean, result: boolean): boolean {
    return x !== result;
}

export function make(x: ConstructorParameters<Factory>[0]): InstanceType<Make> {
    return { flag: x };
}
function make_ensures(x: ConstructorParameters<Make>[0], result: InstanceType<Factory>): boolean {
    return result.flag === x;
}
