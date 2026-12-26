declare global {
    namespace JSX {
        type Element = bigint;
        interface IntrinsicElements { [name: string]: { value?: bigint; "xml:lang"?: string }; }
    }
}

function h(tag: string, props: { value?: bigint; "xml:lang"?: string } | null, ...children: (bigint | string)[]): bigint {
    return children.reduce<bigint>((a, b) => -2n * a + 3n * (typeof b === "string" ? BigInt(b.length) : b) - 7n,
        (props?.value ?? 0n) + BigInt(props?.["xml:lang"]?.length ?? 0));
}

const Fragment = "fragment";

export function reducer(x: bigint): bigint {
    return <box value={x}>{x + 1n}🙂</box>;
}

function reducer_ensures(x: bigint, result: bigint): boolean {
    return result === 7n - 2n * x;
}
