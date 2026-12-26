type State = "idle" | "running" | "done";

export function advance(state: State): State {
    switch (state) {
        case "idle": return "running";
        case "running": return "done";
        case "done": return state;
    }
}

function advance_ensures(state: State, result: State): boolean {
    return state === "idle" ? result === "running" : result === "done";
}

export function finished(state: State): boolean {
    return advance(state) === "done";
}

function finished_ensures(state: State, result: boolean): boolean {
    return result === (state !== "idle");
}
