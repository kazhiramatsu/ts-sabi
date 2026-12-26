// Standalone diagnostic for Node and the JavaScriptCore shell.
// A pending sample describes an observation, not a proof of divergence.
(function () {
  const write = typeof print === "function" ? print : text => console.log(text);
  const cases = ["normal", "callThrows", "getterThrows", "badResult", "absent", "done"];
  const outputs = [];
  for (const mode of cases) {
    const trace = [];
    const iterator = {
      [Symbol.iterator]() { return this; },
      next() {
        trace.push("next");
        return { done: mode === "done", value: Promise.reject(41n) };
      },
      get return() {
        trace.push("lookup");
        if (mode === "absent") return undefined;
        if (mode === "getterThrows") throw 27n;
        return function () {
          trace.push("call");
          if (mode === "callThrows") throw 28n;
          return mode === "badResult" ? 0n : {};
        };
      },
    };
    async function consume() {
      for await (const value of iterator) {
        trace.push("entered");
        return value;
      }
    }
    const row = { mode, trace, status: "pending" };
    outputs.push(row);
    consume().then(
      () => { row.status = "fulfilled"; },
      reason => { row.status = "rejected " + reason; },
    );
  }
  for (const delay of [0, 10, 100]) {
    setTimeout(() => write(JSON.stringify({ delay, outputs })), delay);
  }
})();
