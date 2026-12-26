interface Outcome {
    stopped: boolean | undefined;
    before: boolean | undefined;
    removed: boolean | undefined;
    after: boolean | undefined;
    own: boolean;
    extensible: boolean;
    value: bigint | undefined;
}

export function inspect(x: bigint, close: boolean, strict: boolean): Outcome {
    const target: { value?: bigint } = {};
    Object.defineProperty(target, "value", { value: x + 1n, configurable: false });
    const proxy = new Proxy(target, {
        preventExtensions(t) { Object.preventExtensions(t); return false; },
        has(t, key) { return false; },
        deleteProperty(t, key) { return true; }
    });
    let stopped: boolean | undefined;
    let before: boolean | undefined;
    let removed: boolean | undefined;
    let after: boolean | undefined;
    if (close) {
        try {
            if (strict) { Object.preventExtensions(proxy); stopped = true; }
            else { stopped = Reflect.preventExtensions(proxy); }
        } catch { stopped = undefined; }
    }
    try { before = "value" in proxy; } catch { before = undefined; }
    try {
        if (strict) { removed = delete proxy.value; }
        else { removed = Reflect.deleteProperty(proxy, "value"); }
    } catch { removed = undefined; }
    try { after = Reflect.has(proxy, "value"); } catch { after = undefined; }
    return {
        stopped, before, removed, after,
        own: Object.hasOwn(target, "value"),
        extensible: Object.isExtensible(target),
        value: target.value
    };
}

function inspect_ensures(x: bigint, close: boolean, strict: boolean, result: Outcome): boolean {
    return result.stopped === (close && !strict ? false : undefined) &&
        result.before === undefined &&
        result.removed === undefined &&
        result.after === undefined &&
        result.own === true &&
        result.extensible === !close &&
        result.value === x + 1n;
}
