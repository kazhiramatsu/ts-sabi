declare global {
    namespace JSX {
        type Element = bigint;
        interface IntrinsicElements { [name: string]: { value?: bigint; "xml:lang"?: string }; }
    }
}

function h(tag: string, props: { value?: bigint; "xml:lang"?: string } | null, ...children: (bigint | string)[]): bigint {
    return children.reduce<bigint>((a, b) => a * 2n + (typeof b === "string" ? BigInt(b.length) : b),
        props === null ? 1n : (props.value ?? 0n) + BigInt(props["xml:lang"]?.length ?? 0));
}

const Fragment = "fragment";

export function presence(x: bigint): bigint {
    return <><a {...{}}/><a/>{x}</>;
}

function presence_ensures(x: bigint, result: bigint): boolean {
    return result === x + 10n;
}
