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

export function broken(x: bigint): bigint {
    return <><box {...{ value: 7n }} value={x} xml:lang="ja">ab{x + 1n}<svg:path {...{ value: x - 1n }} /></box><empty /></>;
}

function broken_ensures(x: bigint, result: bigint): boolean {
    return result === 22n * x + 49n;
}
