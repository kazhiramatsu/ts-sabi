// ECMA-262 (2025) §§22.2.7.2–4. DotAll matches the sole code point
// at offset 0, so its negative assertion first succeeds at offset 2.
// Compare in Node, Deno or osascript -l JavaScript. On macOS 26.5.1
// (25F80), JavaScriptCore 21624.2.5.11.4, Node v25.2.1 (V8 14.1.146.11-node.14)
// and Deno 2.6.3 (V8 14.2.231.17-rusty) all report [1,1].
(() => {
  const r = /(?!.)/gsu;
  const s = "\u{10000}";
  const output = JSON.stringify([r.exec(s)?.index ?? null, r.lastIndex]);
  if (typeof process !== "undefined" || typeof Deno !== "undefined") console.log(output);
  return output;
})();
