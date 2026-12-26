const left = Symbol("tag");
const right = Symbol("tag");

class Packet {
    [right] = 2n;
    value = 3n;
    [left] = 4n;
    [2] = 1n;
}

class Sink {
    total = 0n;
    set [left](v: bigint) { this.total = this.total * 10n + v; }
    set [right](v: bigint) { this.total = this.total * 10n + v; }
    set value(v: bigint) { this.total = this.total * 10n + v; }
    set [2](v: bigint) { this.total = this.total * 10n + v; }
}

export function collect(x: bigint): bigint {
    const source = new Packet();
    Object.defineProperty(source, "value", {
        enumerable: true,
        get() {
            Object.defineProperty(source, left, { enumerable: false });
            return x;
        }
    });
    const target = Object.assign(new Sink(), source);
    const copy = { ...source };
    return target.total + (copy[left] ?? 0n) + copy[right];
}

function collect_ensures(
    x: bigint,
    result: bigint,
    total: bigint,
    copiedLeft: bigint | undefined,
    copiedRight: bigint,
    calls: string
): boolean {
    return result === 10n * x + 104n && total === 10n * x + 102n &&
        copiedLeft === undefined && copiedRight === 2n && calls === "2,get,value,right,get";
}
