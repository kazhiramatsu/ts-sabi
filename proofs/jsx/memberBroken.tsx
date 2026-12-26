declare global {
    namespace JSX {
        type Element = bigint;
        interface IntrinsicElements { [name: string]: { value?: bigint; "xml:lang"?: string }; }
    }
}

function h(tag: string | ((props: { value: bigint }) => bigint), props: { value?: bigint; "xml:lang"?: string } | null, ...children: (bigint | string)[]): bigint {
    const total = children.reduce<bigint>((a, b) => a * 2n + (typeof b === "string" ? BigInt(b.length) : b),
        props === null ? 1n : (props.value ?? 0n) + BigInt(props["xml:lang"]?.length ?? 0));
    return typeof tag === "string" ? total : tag({ value: total });
}

const Fragment = "fragment";

function Score<T extends bigint>(props: { value: T }): bigint {
    return props.value * 3n + 2n;
}

const UI = { Score };

export function memberBroken(x: bigint): bigint {
    return <UI.Score<bigint> value={x}>{...[x + 1n, x - 1n]}</UI.Score>;
}

function memberBroken_ensures(x: bigint, result: bigint): boolean {
    return result === 21n * x + 4n;
}
