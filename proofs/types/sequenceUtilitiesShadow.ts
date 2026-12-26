type Readonly<T> = T;
type Partial<T> = "custom";
type Required<T> = T;
type Input<T> = Required<ReadonlyArray<T>>;
type Local<Readonly> = Readonly;

export type check_array = [Readonly<number[]>, number[]];
export type check_tuple = [Partial<[1, 2]>, "custom"];
export type check_required = [Input<undefined>, readonly undefined[]];
export type check_param = [Local<false>, false];
