enum State {
    Prefix = "state",
    Active = Prefix + "-on",
    Idle = State.Prefix + "-off",
    Alias = Active,
}

export function score(x: bigint): bigint {
    return State.Alias === "state-on" && State.Idle === "state-off" &&
        !Object.hasOwn(State, State.Active) ? 2n * x - 5n : 0n;
}

function score_ensures(x: bigint, result: bigint): boolean {
    return result === x * 2n - 5n;
}
