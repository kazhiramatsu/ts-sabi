// The alternate spellings produce the same two UTF-16 code units.
export function smile(mode: boolean): string {
    return mode ? "\u{1F600}" : "\ud83d\ude00";
}

function smile_ensures(mode: boolean, r: string): boolean {
    return r === "😀" && r[0] === "\uD83D" && r[1] === "\uDE00";
}

function continued(): string {
    return "ab\
cd" + "\0\x09\n\r" + '\/\\\"\'';
}

function continued_ensures(r: string): boolean {
    return r === "abcd\x00\t\u000a\u{D}/\\\"'";
}

function notNormalized(): string {
    return "\u0065\u0301";
}

function notNormalized_ensures(r: string): boolean {
    return r !== "é" && r === "é";
}
