export function use(x: bigint): bigint {
    let log = 0n;
    function onClass(value: Function, context: ClassDecoratorContext) {
        context.addInitializer(function () { log = log * 10n + 1n; });
    }
    function afterClass(value: Function, context: ClassDecoratorContext) {
        context.addInitializer(function () { log = log * 10n + 4n; });
    }
    function onMethod(value: (this: Box) => bigint, context: ClassMethodDecoratorContext<Box, (this: Box) => bigint>) {
        context.addInitializer(function () { log = log * 10n + 2n; });
        return function (this: Box) { return value.call(this) + 1n; };
    }
    function afterMethod(value: (this: Box) => bigint, context: ClassMethodDecoratorContext<Box, (this: Box) => bigint>) {
        context.addInitializer(function () { log = log * 10n + 5n; });
        return function (this: Box) { return value.call(this) + 2n; };
    }
    function onSlot(value: ClassAccessorDecoratorTarget<Box, bigint>, context: ClassAccessorDecoratorContext<Box, bigint>) {
        context.addInitializer(function () { log = log * 10n + 3n; });
        return {
            init(v: bigint) { return v * 2n; },
            get(this: Box) { return value.get.call(this) + 3n; },
            set(this: Box, v: bigint) { value.set.call(this, v + 4n); }
        };
    }
    function afterSlot(value: ClassAccessorDecoratorTarget<Box, bigint>, context: ClassAccessorDecoratorContext<Box, bigint>) {
        context.addInitializer(function () { log = log * 10n + 6n; });
        return {
            init(v: bigint) { return v + 5n; },
            get(this: Box) { return value.get.call(this) + 7n; },
            set(this: Box, v: bigint) { value.set.call(this, v * 3n); }
        };
    }
    @onClass
    @afterClass
    class Box {
        @onMethod
        @afterMethod
        read(): bigint { return this.amount; }
        @onSlot
        @afterSlot
        accessor amount = x;
    }
    const box = new Box();
    box.amount = box.read();
    return box.read() + log;
}
function use_ensures(x: bigint, result: bigint): boolean {
    return result === x * 6n + 415342n;
}
