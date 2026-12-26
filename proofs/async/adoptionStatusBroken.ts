export function use(x: bigint): Promise<bigint> {
  return Promise.resolve(x).then(y => Promise.resolve(y).then(z => {
    if (z < 0n) {
      throw z;
    }
    return z;
  }));
}
function use_ensures(x: bigint, result: bigint): boolean {
  return result === x;
}
