export function startsA(x: string | number | null): boolean {
    return typeof x === "string" && x.length > 0 && x[0] === "A";
}

function startsA_ensures(x: string | number | null, result: boolean): boolean {
    if (typeof x === "string") {
        return x.length === 0 ? !result : result === (x[0] === "A");
    }
    return !result;
}
