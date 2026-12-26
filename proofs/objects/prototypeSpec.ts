interface Cell {
    value?: bigint;
}

export class Marker {
    static accepts(item: Cell): boolean {
        return "value" in item && item instanceof Marker;
    }
}

export function adopt(item: Cell, parent: Cell | null): boolean {
    const accepted = Reflect.setPrototypeOf(item, parent);
    const repeated = Reflect.setPrototypeOf(item, parent);
    const matched = Marker.accepts(item);
    return accepted && repeated && matched;
}

function adopt_ensures(
    same: boolean,
    extensible: boolean,
    cycle: boolean,
    own: boolean,
    inherited: boolean,
    branded: boolean,
    accepted: boolean,
    repeated: boolean,
    matched: boolean,
    result: boolean
): boolean {
    return accepted === repeated &&
        accepted === (same || (extensible && !cycle)) &&
        matched === ((own || inherited) && branded) &&
        result === (accepted && matched);
}
