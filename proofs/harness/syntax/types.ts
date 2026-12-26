// Type operators, predicate declarations and callable object members.
export const key: unique symbol = Symbol("key");

interface Collection<out T> {
    readonly [key]: T;
    readonly [index: number]: T;
    size?: number;
    first(): this;
    valid(value: unknown): value is T;
}

interface Factory<in I, out O> {
    (input: I): O;
    new (input: I): O;
    get version(): string;
    set version(value: string);
}

declare function check<T>(input: unknown, guard: (v: unknown) => v is T): asserts input is T;
declare function assert(test: unknown): asserts test;
declare function tuple<const T extends readonly unknown[]>(...items: T): T;

type Constructor<T> = abstract new (...args: any[]) => T;
type Index<V, K extends keyof V = keyof V> = V[K];
type Instance<C> = C extends Constructor<infer T extends object> ? T : never;
type Values = (string | number | bigint | symbol | boolean | null | undefined)[];
type Message = readonly [topic: string, priority?: number, ...payload: unknown[]];
type Arguments = [string, number?, ...boolean[]];
type Tags = "text" | `raw` | true | false | -42 | 1n;
type Payload = { tag: Tags } & { data: Values };
type RequestHandler = (this: Collection<Payload>, input: Payload) => void;
type ConstructorFunction = typeof tuple<readonly [number]>;
type Imported = import("./types", { with: { "resolution-mode": "import" } }).Collection<Tags>;
type ModuleShape = typeof import("./types");

export enum Mode {
    Read = 1,
    Write = 2,
    Both = Read | Write,
}
export namespace Records.Types {
    export type Entry = readonly [Mode, Payload];
}
type Entry = Records.Types.Entry;
const entry = [Mode.Read, { tag: "text", data: [] }] as const satisfies Entry;
const first = <Payload>entry[1]!;
const makeTuple = tuple<readonly [number, string]>;
type Fields<T> = {
    -readonly [K in keyof T as `get${Capitalize<string & K>}For${number}`]-?: () => T[K];
};
