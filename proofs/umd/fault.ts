declare var module: { exports: unknown } | undefined;
declare var define: { (deps: [], factory: () => unknown): void; amd: boolean; } | undefined;
declare var Cost: {
    quote(x: bigint): bigint;
    factor(x: bigint): bigint;
};

(function (factory: () => typeof Cost) {
    if (typeof module === "object" && module !== null) {
        module.exports = factory();
    } else if (typeof define === "function" && define.amd) {
        define([], factory);
    } else {
        globalThis.Cost = factory();
    }
})(function () {
    function quote(x: bigint): bigint {
        return factor(x) + 1n;
    }
    function quote_ensures(x: bigint, result: bigint): boolean {
        return result === x + 1n;
    }
    function factor(x: bigint): bigint {
        return 2n * x;
    }
    function factor_ensures(x: bigint, result: bigint): boolean {
        return result === x + x;
    }
    return { quote, factor };
});
