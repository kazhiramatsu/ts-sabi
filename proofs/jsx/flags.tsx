declare global {
    namespace JSX {
        type Element = bigint;
        interface IntrinsicElements { [name: string]: { value?: bigint; "xml:lang"?: string; active?: boolean }; }
    }
}

function h(tag: string, props: { value?: bigint; "xml:lang"?: string; active?: boolean } | null, ...children: (bigint | string)[]): bigint {
    return children.reduce<bigint>((a, b) => a * 2n + (typeof b === "string" ? BigInt(b.length) : b),
        (props?.value ?? 0n) + BigInt(props?.["xml:lang"]?.length ?? 0) + (props?.active ? 1n : 0n));
}

const Fragment = "fragment";

export function flags(x: bigint): bigint {
    return <box active value={x}>{...[x + 1n, x - 1n]}</box>;
}

function flags_ensures(x: bigint, result: bigint): boolean {
    return result === 7n * x + 5n;
}
