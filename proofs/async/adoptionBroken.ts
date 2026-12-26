export function use(x: bigint): Promise<bigint> {
  return Promise.resolve(x)
    .then(y => Promise.resolve(y + 1n).then(z => z + y))
    .then(v => v - 1n);
}
function use_ensures(x: bigint, result: bigint): boolean {
  return result === x;
}
