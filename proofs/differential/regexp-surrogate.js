// Run unchanged in Node, Deno, or osascript -l JavaScript.
// In u mode, ECMA-262 (2025) §§22.2.7.2–3 tests offsets 0, 1, 3, 4.
// Offset 2 is between the halves of U+10000 and is never a candidate.
// Expected [null,2,false,true]. V8 14.1 and 14.2 gave [2,2,true,true].
(() => {
  const s = "0\u{10000}0";
  const output = JSON.stringify([
    /\B/u.exec(s)?.index ?? null,
    /\B/.exec(s)?.index ?? null,
    /\B/u.test(s),
    /\B/.test(s),
  ]);
  if (typeof process !== "undefined" || typeof Deno !== "undefined") console.log(output);
  return output;
})();
