declare var module: { exports: unknown } | undefined;
declare var define: { (deps: [], factory: () => unknown): void; amd: boolean; } | undefined;
declare var Toolkit: {
    fee(x: bigint): bigint;
    total(x: bigint, n: bigint): bigint;
};

(function (factory: () => typeof Toolkit) {
    if (typeof module === "object" && module !== null) {
        module.exports = factory();
    } else if (typeof define === "function" && define.amd) {
        define([], factory);
    } else {
        globalThis.Toolkit = factory();
    }
})(function () {
    function bump(x: bigint): bigint {
        return x + 1n;
    }
    function bump_ensures(x: bigint, result: bigint): boolean {
        return result === 1n + x;
    }
    function fee(x: bigint): bigint {
        return bump(x) + 2n;
    }
    function fee_ensures(x: bigint, result: bigint): boolean {
        return result === x + 3n;
    }
    function total(x: bigint, n: bigint): bigint {
        return n * fee(x);
    }
    function total_ensures(x: bigint, n: bigint, result: bigint): boolean {
        return result === x * n + 3n * n;
    }
    return { total, fee };
});
