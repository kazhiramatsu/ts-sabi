/// <reference lib="esnext" />
export as namespace Toolkit;
export = Toolkit;
declare namespace Toolkit {
    type Upper<S extends string> = intrinsic;
    interface Token { readonly package: string; }
    function run(token: Token): Promise<void>;
}
declare global {
    interface Window { toolkit: typeof Toolkit; }
}
declare module "./api" {
    interface Options { silent?: boolean; }
}
