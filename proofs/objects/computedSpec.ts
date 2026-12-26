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
            source[left] += 1n;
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
    return result === 100n * x + 1033n && total === 100n * x + 1025n &&
        copiedLeft === 6n && copiedRight === 2n && calls === "2,get,value,right,left,get";
}
