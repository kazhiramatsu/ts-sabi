export type View<in A, out B> = {
    readonly convert: (input: { readonly value: A }) => { readonly output: B };
    readonly subscribe: (listener: (value: B) => void) => void;
};

export interface Handler<in Item, out Result, in out State> {
    readonly start: (item: Item, state: State) => Result;
    readonly close: () => State;
}
