type Axis = "X" | "Y";
type EventName = `move${Axis}`;

export function horizontal(name: EventName): boolean {
    return name === "moveX";
}
function horizontal_ensures(name: EventName, result: boolean): boolean {
    return result;
}
