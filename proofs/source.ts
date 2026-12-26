// Text in comments and literals is not a module declaration.
// function skipped(x: boolean): boolean { return false; }
export function 半分(x: bigint): bigint {
    const n = x / 2n;
    return n;
}

function 半分_ensures(x: bigint, r: bigint): boolean {
    return r === x / 2n;
}

const \u006cabel = (include: boolean): string =>
    include ? "function hidden() { /* " : 'const a = " }';

/* const bogus = (x: unknown) => false; ***/
const label_ensures = (include: boolean, r: string): boolean =>
    include ? r.startsWith("function") : r.startsWith("const");
