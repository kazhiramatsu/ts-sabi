import { quotient } from "./math.mjs";

export function unguarded(): bigint {
  return quotient(0n);
}
