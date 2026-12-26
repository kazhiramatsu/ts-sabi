type Named = readonly [id: bigint, label?: string, ...flags: boolean[]];
type Plain = [bigint, string?, ...boolean[]];
type Value = Named[number];

export function primary(id: Named[0]): Plain[0] {
    return id + 1n;
}
function primary_ensures(id: bigint, result: bigint): boolean {
    return result === 1n + id;
}

export function optionalLabel(label: Plain[1]): Named[1] {
    return label;
}
function optionalLabel_ensures(label: string | undefined, result: string | undefined): boolean {
    return result === label;
}

export function flag(enabled: Named[10]): Plain[2] {
    return !enabled;
}
function flag_ensures(enabled: boolean, result: boolean): boolean {
    return result !== enabled;
}

export function element(value: Value): Plain[number] {
    return value;
}
function element_ensures(value: string | bigint | boolean | undefined,
                         result: string | bigint | boolean | undefined): boolean {
    return result === value;
}
