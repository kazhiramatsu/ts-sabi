class Base {
    #x: bigint = 0n;
    constructor(public readonly seed: bigint) {
        this.#x = this.seed + 1n;
        this.value();
    }
    value(): bigint {
        return this.#x;
    }
}

class Counter extends Base {
    #delta: bigint = super.value();
    constructor(seed: bigint, public readonly step: bigint) {
        super(seed);
        this.#delta += this.step;
    }
    override value(): bigint {
        return super.value() + this.#delta;
    }
}

export function score(x: bigint): bigint {
    return new Counter(x, 2n).value();
}
function score_ensures(
    x: bigint,
    result: bigint | undefined,
    threw: boolean,
    seed: bigint,
    base: bigint,
    step: bigint | undefined,
    delta: bigint | undefined
): boolean {
    return threw && result === undefined && seed === x && base === x + 1n &&
        step === undefined && delta === undefined;
}
