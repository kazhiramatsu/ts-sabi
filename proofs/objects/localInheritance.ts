class Base {
    value(a: bigint): bigint {
        return 2n * a;
    }
}
class Derived extends Base {
    #delta = 3n;
    override value(v: bigint): bigint {
        return super.value(v) - this.#delta;
    }
}

export function score(x: bigint): bigint {
    return new Derived().value(x + 2n);
}
function score_ensures(x: bigint, result: bigint): boolean {
    return result === 2n * x + 1n;
}
