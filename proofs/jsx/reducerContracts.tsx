declare global {
    namespace JSX {
        type Element = bigint;
        interface IntrinsicElements { [name: string]: { value?: bigint; "xml:lang"?: string }; }
    }
}

function h(tag: string | ((props: { value: bigint }) => bigint), props: { value?: bigint; "xml:lang"?: string } | null, ...children: (bigint | string)[]): bigint {
    const total = children.reduce<bigint>((a, b) => 2n * a + 3n * (typeof b === "string" ? BigInt(b.length) : b) + 1n,
        props === null ? 1n : (props.value ?? 0n) + BigInt(props["xml:lang"]?.length ?? 0));
    return typeof tag === "string" ? total : tag({ value: total });
}

const Fragment = "fragment";

function Score(props: { value: bigint }): bigint {
    return <badge value={props.value}><small value={props.value + 2n}/></badge>;
}

function Score_ensures(props: { value: bigint }, result: bigint): boolean {
    return result === 5n * props.value + 7n;
}

function Shift(props: { value: bigint }): bigint {
    return <row value={-props.value - 2n}><Score value={props.value - 1n}/></row>;
}

function Shift_ensures(props: { value: bigint }, result: bigint): boolean {
    return result === 13n * props.value + 3n;
}

export function render(x: bigint): bigint {
    return <Shift value={x}><Score value={x + 1n}/><Score value={2n}/></Shift>;
}

function render_ensures(x: bigint, result: bigint): boolean {
    return result === 442n * x + 1641n;
}
