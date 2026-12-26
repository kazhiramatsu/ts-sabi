// A contextual keyword can be a parameter name. No semicolon precedes
// the next declaration, whose return type contains an intersection.
export const numeric = (type: string | number | bigint): type is bigint | number =>
    "number" === typeof type || typeof type === "\x62igint"

export function text(
    x: (string | null | number) & (string | null),
): x is string & (string | boolean) {
    return !(typeof x === "obj\u0065ct" || false) && true;
}

function isBoolean(値: string | symbol | boolean | null): 値 is boolean {
    return typeof 値 === "\u{62}oolean" || false && typeof 値 === "symbol";
}

const hasNoValue = (x: number | null | undefined): x is null | undefined => {
    return null == x;
};
