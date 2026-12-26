function answer(): bigint {
    return 6n * 7n;
}

function answer_ensures(out: bigint): boolean {
    return out === 42n;
}

export = answer;
