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

function Score(props: { value: bigint }): bigint {
    return <badge value={props.value}><small value={props.value + 2n}/></badge>;
}

function Shift(props: { value: bigint }): bigint {
    return <row value={-props.value - 2n}><Score value={props.value - 1n}/></row>;
}

export function componentBody(x: bigint): bigint {
    return <Shift value={x}><Score value={x + 1n}/><Score value={2n}/></Shift>;
}

function componentBody_ensures(x: bigint, result: bigint): boolean {
    return result === 10n * x + 13n;
}
