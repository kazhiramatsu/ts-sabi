type Options = {
    readonly enabled: boolean;
    readonly logged: boolean;
    readonly id: bigint;
    readonly title: string;
};

type Mode =
    | { readonly enabled: false; readonly logged: false }
    | { readonly enabled: false; readonly logged: true }
    | { readonly enabled: true; readonly logged: false; readonly id: bigint }
    | { readonly enabled: true; readonly logged: true; readonly id: bigint; readonly title: string };

// All four combinations of the two flags are covered by the four variants.
export function configure(x: Options): Mode {
    return x;
}

function configure_ensures(x: Options, result: Mode): boolean {
    if (!result.enabled) return !x.enabled && result.logged === x.logged;
    return x.enabled && result.logged === x.logged && result.id === x.id &&
        (!result.logged || result.title === x.title);
}

type LogEntry = { readonly id: bigint; readonly title: string };

export function entry(mode: Mode): LogEntry {
    if (mode.enabled && mode.logged) return mode;
    return { id: 0n, title: "" };
}

function entry_ensures(mode: Mode, result: LogEntry): boolean {
    if (!mode.enabled || !mode.logged) return result.id === 0n && result.title === "";
    return result.id === mode.id && result.title === mode.title;
}
