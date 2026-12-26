import { both } from "./choose.js";

// Type arguments are erased. The three falsy primitives remain unboxed.
export const expected = { ok: true };
export const byNumber: typeof expected = both<Number, typeof expected>(-0, expected);
export const byString: typeof expected = both<String, typeof expected>("", expected);
export const byBoolean: typeof expected = both<Boolean, typeof expected>(false, expected);
export const byObject: typeof expected = both(new Number(-0), expected);
