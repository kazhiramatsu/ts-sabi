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

export function unicode(x: bigint): bigint {
    return <box value={x} xml:lang="日&amp;🙂">日本語😀&amp;&#127759;&#x1F680;&#xD800;{"あ🚃\n"}{"&amp;"}</box>;
}

function unicode_ensures(x: bigint, result: bigint): boolean {
    return result === 8n * x + 89n;
}
