export function use(x: bigint): Promise<bigint> {
    let log = 0n;
    const result = new Promise<unknown>((resolve, reject) => {
        class Box {
            get then() {
                log = log * 10n + 1n;
                reject(x - 1n);
                resolve(x - 2n);
                return function (this: Box, ok: (n: bigint) => void, fail: (n: bigint) => void) {
                    log = log * 10n + 2n;
                    ok(x + log);
                    fail(x);
                    throw x;
                };
            }
        }
        const value: Box = new Proxy(new Box(), {
            get(obj, key, self) {
                log = log * 10n + 3n;
                reject(x);
                return Reflect.get(obj, key, self);
            }
        });
        resolve(value);
        log = log * 10n + 4n;
        reject(x);
    });
    return result.then(v => typeof v === "bigint" ? v : 0n);
}
function use_ensures(x: bigint, result: bigint): boolean {
    return result === x + 3142n;
}
