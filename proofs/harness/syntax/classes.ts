// Decorated classes, parameter properties, private brands and accessors.
declare const trace: any;
interface Counter {
    advance(by?: number): number;
}

abstract class Base {
    protected count = 0;
    abstract advance(by?: number): number;
    reset() { this.count = 0; }
}

@trace("counter")
export class Stepper extends Base implements Counter {
    ;
    #enabled = true;
    private label!: string;
    static instances: Stepper[];
    static { this.instances = []; }

    @trace("size")
    accessor size = 1;

    constructor(@trace("id") public readonly id: string) {
        super();
        Stepper.instances.push(this);
    }

    get value(): number { return this.count; }
    set value(next: number) { this.count = next; }

    @trace("advance")
    override advance(by = this.size) {
        if (this.#enabled) this.count += by;
        return this.count;
    }

    static isStepper(x: object): x is Stepper {
        return #enabled in x;
    }

    [Symbol.iterator]() { return [this.value].values(); }
}

export const Derived = class extends Stepper {
    override reset() { super.reset(); }
};
