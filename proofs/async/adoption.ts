export function use(x: bigint): Promise<bigint> {
  return Promise.resolve(x)
    .then(y => Promise.resolve(y + 1n).then(z => z * y + x))
    .then(v => Promise.reject(v + 2n))
    .catch((e: bigint) => Promise.resolve(e - 1n))
    .then(n => n + 3n);
}
function use_ensures(x: bigint, result: bigint): boolean {
  return result === x * x + 2n * x + 4n;
}
