export async function use(x: bigint): Promise<bigint> {
    let log = 0n;
    const stack = new DisposableStack();
    stack.use({
        [Symbol.dispose]() {
            log = log * 10n + 1n;
            throw x + 1n;
        }
    });
    stack.adopt(x + 2n, (value) => {
        log = log * 10n + 2n;
        throw value;
    });
    const moved = stack.move();
    if (!stack.disposed || moved.disposed) {
        throw 0n;
    }
    moved.defer(() => {
        if (!moved.disposed) {
            throw 0n;
        }
        moved.dispose();
        log = log * 10n + 3n;
    });
    try {
        moved.dispose();
    } catch (e) {
        if (e instanceof SuppressedError) {
            const newest: bigint = e.error;
            const older: bigint = e.suppressed;
            throw log + newest * 10n + older;
        }
        if (typeof e === "bigint") {
            return log + e;
        }
        throw e;
    }
    moved.dispose();
    return log;
}
function use_ensures(x: bigint, result: bigint): boolean {
    return result === 11n * x + 333n;
}
