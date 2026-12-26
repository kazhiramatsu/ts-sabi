# TypeScript の型仕様を Lean で検証する

[検証器の準備](README.ja.md) · [出力 JS の検証](Operations.ja.md) · [ハーネスと KPI](harness/README.ja.md) · [English](Types.md)

`--type-level` は単独の `.ts` を受け取り、型エイリアスの仕様、型引数の変性、ジェネリック関数の戻り値のいずれかを検査します。ファイルごとに 1 種類を選び、全宣言を読みます。Rust 版コンパイラで strict 型検査を行い、Lean が同じソースから対象と判定結果を復元します。このモードは出力 JS を必要としません。

```sh
cargo build --locked --release -p tsc-rs-cli
cargo build --locked -p tsc-rs-verify
v=target/debug/ts-verify
"$v" --type-level proofs/types/conditional.ts --emit target/Types.lean
"$v" --type-level proofs/types/conditional.ts --replay target/Types.lean
"$v" --type-level proofs/variance/methods.ts
"$v" --type-level proofs/generics/returnType.ts
"$v" --batch --type-level --jobs 1 --json proofs/types/template.ts proofs/types/tupleInference.ts
```

終了コード 0 は全仕様の成立、1 は検証済みの反例あり、2 は判定不能です。検証対象の入力を変更すると、空白の追加だけでも古い証明書との照合は失敗します。証明書にはソース全文が含まれます。

## 型エイリアスの結果を指定する

```ts
type Item<T> = T extends readonly (infer E)[] ? E : never;
export type check_values = [Item<readonly [1, "x"]>, 1 | "x"];

type DropNull<T> = T extends null ? never : T;
export type DropNull_ensures<T extends 1 | 2 | null> =
    T extends number ? T : never;
```

- `check_名前 = [実際の型, 期待する型]` は両方向に代入できることを要求します。文字列としての同一性や、すべての型演算で置き換えられることは保証しません。
- `名前_ensures` は先に宣言した型エイリアスに同じ型引数を渡して比較します。その他のエイリアスは補助定義です。検証対象が 0 件なら停止します。
- 上の `DropNull` では、`never`、各リテラル、2 要素の各 union、全体の 8 通りを検査します。全パラメーターの制約に含まれるリテラルは合計 10 個までです。複数の型引数には部分集合の直積を使います。上限を超えた場合や、ある組み合わせを解釈できない場合は、残りの組み合わせだけで成功を返すことはありません。

[条件型](https://www.typescriptlang.org/docs/handbook/2/conditional-types.html)の分配、`[T]` での分配抑制、`infer`、配列、タプル、文字列の展開を扱います。[タプルの例](types/tupleInference.ts)は先頭・末尾・残りの要素と `readonly` の違いを、[テンプレートの例](types/template.ts)は文字列の直積と UTF-16 の絵文字を検査します。テンプレート展開は 128 通り、各文字列は 4096 コード単位までです。数値リテラルは安全な整数を扱います。`any`、未対応の再帰型、依存する型引数の制約、無制限の型引数を列挙する仕様は検証できません。

[型の代入規則](TypeLevelTypes.lean)で、モデル内の任意の型要素について受け入れ集合の一致を定義しています。[型評価](TypeLevelSemantics.lean)と[ソースの読取り](TypeLevel.lean)を通じて、証明書の `type_level_coverage` は各対象と検査数を、`type_level_program` は全仕様の成否を結び付けます。[反例](types/conditionalFault.ts)では、`Joined<"x" | "y">` が `2` になり、期待型 `1 | 2` のうち `1` が代入できません。

## 型引数の向きを検査する

`--variance` でも指定できます。[変性注釈](https://www.typescriptlang.org/docs/handbook/2/generics.html#variance-annotations)を含む型エイリアスとインターフェースが対象です。モデルは各構造内の引数、戻り値、プロパティを追跡します。同じ宣言の 2 つのインスタンスについて、注釈の方向を満たすすべての置換で構造上の代入関係を証明します。無注釈のパラメーターは固定します。型推論の結果と注釈の一致は要求しません。

[メソッド](variance/methods.ts)の引数と[関数型のプロパティ](variance/methodsBroken.ts)で関係が変わる例があります。反例には `string` と `string | number` を使います。変性に固有のコンパイラ診断 TS2636 は、[Lean の反証](VarianceProgram.lean)と宣言名の集合が一致するときだけ扱います。ほかの型エラーがあれば判定不能です。

## 型アサーションを検査する

```ts
export function changed<T extends bigint>(x: T): T {
    return 1n as T;
}
```

[型アサーション](https://www.typescriptlang.org/docs/handbook/2/everyday-types.html#type-assertions)は実行時に消えます。この例はコンパイラの検査を通りますが、`T = 0n`、`x = 0n` で戻り値が `1n` になり、宣言を満たしません。

```sh
"$v" --generic-type proofs/generics/falseType.ts
"$v" --generic proofs/generics/generic.ts --emit-js target/Generic.mjs --emit target/Generic.lean
"$v" --generic proofs/generics/genericFault.ts
```

1 番目と 3 番目は意図的に反例を含みます。`--generic-type` はソース上の戻り値を、`--generic` は加えて出力 JS との一致を検査します。対象は 1 つの型引数と 1 つの値引数を取る純粋な関数です。型引数は制約内の任意の値集合です。型引数が和・積の中に正に出現するため、違反があれば空集合か入力だけを含む集合でも再現できることを [Lean](GenericFunction.lean) で証明しています。すべての集合を TypeScript の型構文で書けるとは限りません。

[実行の証明](GenericFunctionMachine.lean)ではプリミティブ入力について、出力の読取り、関数の呼び出し、外部状態不変、空のアクセス履歴を結び付けます。オブジェクトや関数の参照は型検証用のモデルだけで扱い、プロパティや呼び出しを許しません。通常の関数に値の仕様を付ける場合は [`--pure`](README.ja.md#副作用のない関数から始める) を使います。

## 保証の境界

証明対象は Lean に記述した規則のもとでのソースと仕様の関係です。Rust コンパイラ全体、TypeScript の全型規則との一致、JS エンジン自体の正しさは未証明です。[差分テスト](differential/README.md)では Rust 版と TypeScript 7 に別々の検査式を渡し、モデルのずれを探します。コンパイラの成功や有限個のテストの一致だけで証明を成立させることはありません。
