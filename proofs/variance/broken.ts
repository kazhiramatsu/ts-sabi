export type BadSink<out T> = { put: (value: T) => void };
export interface BadSource<in T> { readonly item: T; }
export type GoodMap<in A, out B> = (value: A) => B;
export type BadNested<in T> = (listener: (value: T) => void) => void;
