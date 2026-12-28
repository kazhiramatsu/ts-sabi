import { quotient } from "./math.mjs";

export function quotients(xs: bigint[]): bigint[] {
  return xs.map(quotient);
}
