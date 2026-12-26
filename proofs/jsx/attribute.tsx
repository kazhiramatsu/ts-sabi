declare global {
    namespace JSX {
        type Element = bigint;
        interface IntrinsicElements { [name: string]: { value?: bigint; "xml:lang"?: string }; }
    }
}

function h(tag: string, props: { value?: bigint; "xml:lang"?: string } | null, ...children: (bigint | string)[]): bigint {
    return children.reduce<bigint>((a, b) => a * 2n + (typeof b === "string" ? BigInt(b.length) : b),
        (props?.value ?? 0n) + BigInt(props?.["xml:lang"]?.length ?? 0));
}

const Fragment = "fragment";

export function attribute(x: bigint): bigint {
    return <box value=<><badge value={x}/>ok</>>{x}</box>;
}

function attribute_ensures(x: bigint, result: bigint): boolean {
    return result === 5n * x + 4n;
}
