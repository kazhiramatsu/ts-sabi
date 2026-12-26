enum Mode {
    Start = 1,
    Alias = Start,
}

export function wrong(x: bigint): bigint {
    return Mode[Mode.Start] === "Start" ? x : 2n * x;
}

function wrong_ensures(x: bigint, result: bigint): boolean {
    return result === x;
}
