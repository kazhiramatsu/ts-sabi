function quotient(x: bigint): bigint {
  return 42n / x;
}
export function guarded(x: bigint): bigint {
  return x && quotient(x);
}
export function eager(x: bigint): bigint {
  return x && quotient(x);
}
