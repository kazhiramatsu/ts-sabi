// Binding patterns, holes, object members and optional chains.
const { items: [start = 0, , ...tail], ...settings } = input;
let [x, , y] = [start, , ...tail];
const options = {
    ...settings,
    start,
    ["row" + x]: y,
    handle: function handle(event) { return event?.data?.[0]?.(x); },
    test(value) { return /^(?:ab)+[0-9]$/iu.test(value); },
};
const describe = value => value instanceof Array ? "array" : typeof value;
const literals = [1_024, 1.5e-2, 0b101, 0o17, 0xFF, 9_001n];
const selected = (delete options.start, void 0) ?? new Map([...tail]);

// All assignment families and the corresponding binary operators.
function mix(a, b) {
    a += b; a -= b; a *= b; a /= b; a %= b; a **= b;
    a <<= b; a >>= b; a >>>= b;
    a &= b; a |= b; a ^= b;
    a ||= b; a &&= b; a ??= b;
    const signed = -a + +b - (a * b) / (a % b) ** 2;
    const shifted = (a << 1) ^ (a >> 1) | (a >>> 2) & ~b;
    const compare = (a > b || a < b) && (a <= b || a >= b);
    const equal = [a == b, a === b, a != b, a !== b];
    return [signed, shifted, compare, equal, !a, --a, ++b, a++, b--];
}

class Cursor {
    #position = 0;

    constructor(items) {
        if (new.target === Cursor) this.items = items;
    }

    *[Symbol.iterator]() {
        yield this.#position;
        yield* this.items;
    }

    async *read(stream) {
        for await (const item of stream) yield await item;
    }
}

const format = tag`start ${x} end ${y}.`;
const message = `Value ${format}: ${describe(options)}`;
const constant = `static`;
