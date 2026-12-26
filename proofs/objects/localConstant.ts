class Base {
    value(): bigint {
        return 5n;
    }
}
class Derived extends Base {
    #delta = -2n;
    override value(): bigint {
        return super.value() + this.#delta;
    }
}

export function read(): bigint {
    return new Derived().value();
}
function read_ensures(result: bigint): boolean {
    return result === 3n;
}
