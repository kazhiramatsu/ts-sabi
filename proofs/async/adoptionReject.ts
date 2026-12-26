export function use(x: bigint): Promise<bigint> {
  return Promise.reject<bigint>(x)
    .then(y => Promise.resolve(y + 50n))
    .catch((e: bigint) => {
      return Promise.reject<bigint>(e + 1n).catch((z: bigint) => {
        throw x + e + z;
      });
    });
}
function use_rejects(x: bigint, reason: bigint): boolean {
  return reason === 3n * x + 1n;
}
