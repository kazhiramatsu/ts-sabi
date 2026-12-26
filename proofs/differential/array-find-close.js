// Fixed probes use promise reactions as FIFO markers and work in Node
// and JavaScriptCore without V8 hooks, timers or external libraries.
(function () {
    "use strict";
    const emit = typeof print === "function" ? print : console.log;
    function probe(mode, failure) {
        let ticks = 0;
        const events = [];
        const source = {
            [Symbol.iterator]() {
                return {
                    next() {
                        events.push("next");
                        return { done: false, value: 1n };
                    },
                    get return() {
                        events.push("get");
                        if (failure === "getter") throw 22n;
                        return function () {
                            events.push("call");
                            throw 23n;
                        };
                    }
                };
            }
        };
        async function consume() {
            try {
                for await (const value of source) {
                    if (mode === "return") return value;
                    break;
                }
                return 0n;
            } catch (reason) {
                return { mode, failure, reason: String(reason), ticks, events };
            }
        }
        function marker() {
            if (++ticks < 6) Promise.resolve().then(marker);
        }
        Promise.resolve().then(marker);
        consume().then(result => emit(JSON.stringify(result)));
    }
    for (const mode of ["return", "break"]) {
        for (const failure of ["getter", "call"]) probe(mode, failure);
    }
})();
