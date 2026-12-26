declare var module: { exports: unknown } | undefined;
declare var define: { (deps: [], factory: () => unknown): void; amd: boolean; } | undefined;
declare var Meter: {
    unit(): bigint;
    scale(x: bigint): bigint;
};

(function (factory: () => typeof Meter) {
    if (typeof module === "object" && module !== null) {
        module.exports = factory();
    } else if (typeof define === "function" && define.amd) {
        define([], factory);
    } else {
        globalThis.Meter = factory();
    }
})(function () {
    function unit(): bigint {
        return 2n;
    }
    function unit_ensures(result: bigint): boolean {
        return result === 2n;
    }
    function scale(x: bigint): bigint {
        return unit() * x;
    }
    function scale_ensures(x: bigint, result: bigint): boolean {
        return result === x + x;
    }
    return { unit, scale };
});
