import { quotient as divide } from "./math.mjs";

export function guarded(x: bigint): bigint {
  return x && divide(x);
}
