class Base {
    value(): bigint { return 1n; }
}
class Derived extends Base {
    #delta = 2n;
    override value(): bigint { return super.value() + this.#delta; }
}
export function use(): bigint { return new Derived().value(); }
function use_ensures(result: bigint): boolean { return result === 3n; }
