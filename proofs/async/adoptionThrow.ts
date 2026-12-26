export function use(x: bigint): Promise<bigint> {
  return Promise.resolve(x + 1n)
    .then(y => Promise.resolve(y + x).then(z => {
      const delta = y - z;
      throw delta * x;
    }))
    .then(undefined, (e: bigint) => Promise.resolve(e + 1n));
}
function use_ensures(x: bigint, result: bigint): boolean {
  return result === 1n - x * x;
}
