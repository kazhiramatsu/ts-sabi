# TypeScript の型仕様を Lean で検証する

[検証器の準備](README.ja.md) · [出力 JS の検証](Operations.ja.md) · [ハーネスと KPI](harness/README.ja.md) · [English](Types.md)

`--type-level` は単独の `.ts` を受け取り、型エイリアスの仕様、型引数の変性、オーバーロード、型ガード、アサーション関数、ジェネリック関数の戻り値のいずれかを検査します。ファイルごとに 1 種類を選び、全宣言を読みます。Rust 版コンパイラで strict 型検査を行い、Lean が同じソースから対象と判定結果を復元します。このモードは出力 JS を必要としません。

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

[型の代入規則](TypeLevelTypes.lean)では、推移律を使う部分を型要素の受け入れ集合の包含関係で定義します。通常の条件型と型引数の制約では直接の代入を検査し、最終比較ではこれを双方向で行います。[型評価](TypeLevelSemantics.lean)と[ソースの読取り](TypeLevel.lean)を通じて、証明書の `type_level_coverage` は各対象と検査数を、`type_level_program` は全仕様の成否を結び付けます。[反例](types/conditionalFault.ts)では、`Joined<"x" | "y">` が `2` になり、期待型 `1 | 2` のうち `1` が代入できません。

配列の `[]` や添字の `[K]` は直前の型と同じ行に置きます。`type A = [1, 2]` の次の行に `[0];` を書くと、TypeScript は独立した式文として読みます。[ソースの読取り](TypeLevel.lean)はコメント内の改行も確認し、別の文を添字として取り込むことを防ぎます。

### テンプレートリテラル型から文字列を 2 か所取り出す

```ts
type PathParts<T> = T extends `${infer Dir}/${infer Tail}` ? [Dir, Tail] : never;
export type check_path = [PathParts<"a/b/c">, ["a", "b/c"]];
```

[区切りの例](types/templateSplit.ts)では、前後の固定部分を除いた文字列で最初の区切りを使います。重なる区切りがある場合にも、それより前に一致がないことを [Lean で証明](TypeLevelSplit.lean)しています。2 か所に同じ名前を指定すると候補を union にまとめます。区切りがないとき、最初の変数は 1 文字を受け取ります。たとえば `"📦ok"` は `"📦"` と `"ok"` に分かれます。空文字列はこの形式には一致しません。

[反例](types/templateSplitFault.ts)には、最後の `/` で区切るという誤った仕様や、絵文字の先頭 1 コード単位だけを期待する仕様があります。固定部分の端でサロゲートペアを分断できるパターンは対象外です。現在の両コンパイラで判定が異なる 4 例を `node proofs/differential/type-template-boundary.mjs` で再現できます。

### オブジェクトのプロパティを読み、型を変換する

```ts
type Choice = { kind: "left"; value: 1 } | { kind: "right"; message: string };
type Copy<T> = { readonly [P in keyof T]: T[P] };
type Common = { [P in keyof Choice]: Choice[P] };
type Value<T> = T extends { value: infer V } ? V : never;

export type check_keys = [keyof Choice, "kind"];
export type check_tags = [Choice["kind"], "left" | "right"];
export type check_each = [Value<Copy<Choice>>, 1];
export type check_once = [Value<Common>, never];
```

`keyof Choice` に含まれるのは両方の枝に共通する `"kind"` だけです。`Choice["kind"]` では両方の枝から値の型を集めます。[プロパティ参照の例](types/records.ts)では、4 つのキーの部分集合 16 通りで `Profile[K]` を検査します。[反例](types/recordsFault.ts)では片方の枝にしかないキーを期待型に含めています。

`Copy<T>` は型引数の union を枝ごとに変換します。左の枝に `value` が残るので、`check_each` では `1` を取り出せます。具体的な型を使う `Common` は共通キーの `kind` だけを持つオブジェクトを作ります。そのため `check_once` の結果は `never` です。[マップ型の例](types/mapped.ts)では `+readonly`、`-readonly`、`+?`、`-?` も検査します。オブジェクトのプロパティの `readonly` はこの代入判定には影響しません。`strictNullChecks` が有効で `exactOptionalPropertyTypes` が無効の場合、省略可能なプロパティを読むと型に `undefined` が加わります。`-?` は元から省略可能だったプロパティから `undefined` を取り除きます。[反例](types/mappedFault.ts)では、省略可能なプロパティと、値に `undefined` を許す必須プロパティの違いを確認できます。

[オブジェクトの型推論](types/objectInference.ts)は必須プロパティ、リテラルのタグ、同名の `infer` を扱います。同名の候補は union にまとめます。`[T] extends [{ value: infer V }]` と書くと union 全体を一度に判定し、どれかの枝で `value` が欠けているか省略可能なら条件は偽になります。[推論の反例](types/objectInferenceFault.ts)でこの差を確認できます。

[キーの再マップ](types/remap.ts)では `as` でキーの名前を変え、複数の名前に展開したり、除外したりできます。全キーを `never` に変換すると `{}` が残ります。`a` と `b` を同じ `all` に変換すると、値の式は `K` が `"a" | "b"` の状態で一度だけ評価されます。このため[キーが衝突する例](types/remapFault.ts)では `[K] extends ["a"] ? true : false` が `false` になります。変換先は有限個の文字列キーで、変換元と変換先の組はオブジェクトごとに 512 通りまでです。衝突するプロパティの `readonly` や省略可否が異なる場合は拒否します。`{}` とオブジェクト以外の型との比較も判定できない場合があります。

対象は文字列キーの重複がない平坦なオブジェクトで、値はスカラー型とその union です。添字シグネチャ、省略可能なプロパティでの `infer`、別名を経由して分配の判定が曖昧になる場合、共通キーの修飾子が枝によって異なる場合は判定を保留します。標準 ES ライブラリに外部の型拡張がないことを仮定します。たとえば `{ id: 1 }` にも暗黙の `toString` があるため、継承したメンバーの型を調べる必要がある比較は拒否します。[差分テスト](differential/type-level.mjs)では両コンパイラで暗黙の 7 キーと `keyof Object` の一致を検査します。

`check_` と `_ensures` の最終比較では、[片方にしかないキー](types/optionalAssignment.ts)も扱えます。代入先の必須プロパティはすべて代入元にあり、型が適合する必要があります。省略可能なプロパティは欠けていても構いません。ただし、代入先に 1 個以上のプロパティがあり、そのすべてが省略可能なら弱い型です。代入元にもプロパティがあるときは、弱い型と共通のキーが最低 1 個必要です。この拡張は両辺がそれぞれ単一の平坦なオブジェクトで、暗黙の 7 キーがどちらにも宣言されていない場合に限ります。

直接の相互代入と、推移律が成り立つ従来のモデルで受け入れる型の集合が一致することは異なる性質です。たとえば `{ x?: 1 }` と `{ y?: 2 }` は、それぞれ `{}` と相互に代入できますが、[この 2 型を直接比較](types/optionalAssignmentFault.ts)すると共通キーがなく失敗します。従来から判定できた範囲で、判定結果と反例の選択がともに変わらないことを Lean で証明しています。

[条件型と型引数の制約](types/optionalConditions.ts)でも、同じ規則で直接の代入を調べます。裸の型変数を使う条件型と `Extract`、`Exclude` は入力の union に分配し、元の各要素を個別に判定します。たとえば `Extract<{ x?: 1 } | {}, { y?: 2 }>` は `{}` を、同じ引数の `Exclude` は `{ x?: 1 }` を残します。両者は相互に代入できるため、[反例](types/optionalConditionsFault.ts)では `keyof` で違いを確かめています。`[T] extends [U]` のようにタプルで囲むと分配が抑制されます。片方に複数のオブジェクト型が残り、省略キーの規則が必要な比較は保留します。

代入できても、代入元に欠けたプロパティは追加されません。制約を経由して欠けたキーを読むと TypeScript では `unknown` になる場合があり、この読み取りは判定を保留します。補助エイリアスの制約も、型引数を代入した後に一つずつ検査します。たとえば TypeScript は `type R<T extends { y?: 2 }> = T` と `type Bridge<T extends {}> = R<T>` を受け入れます。`Bridge<{ x?: 1 }>` の実引数には `R` の制約と共通のキーがないため、検証器はこの呼び出しを保留します。

### 標準のユーティリティ型を使う

[ユーティリティ型の例](types/utilities.ts)の `Select_ensures` は、指定したキーを残す場合と、それ以外のキーを取り除く場合の結果を比較します。`K` が `never` になる場合を含む全 8 通りが検査対象です。

```ts
type Profile = { readonly id: 1; tag?: "ok" | undefined; active: boolean | undefined };
type Select<K extends keyof Profile> = Pick<Profile, K>;
export type Select_ensures<K extends keyof Profile> = Omit<Profile, Exclude<keyof Profile, K>>;
```

`Partial`、`Required`、`Readonly` はオブジェクトの union を枝ごとに変換します。`Pick` と `Omit` は共通キーから 1 つのオブジェクトを作ります。この違いで後続の条件型の結果が変わる[反例](types/utilitiesFault.ts)があります。`Record` は有限個の文字列キーとスカラー値を扱います。`Extract` と `Exclude` は union の各要素を判定します。`NonNullable` は `null` と `undefined` を除き、`unknown` を `{}` に変換します。

省略可否を取り除く結果は、型引数の代入とプロパティ参照の順序に左右されます。`type G<T> = Required<{ x?: T }>["x"]` では代入前にプロパティを参照するため、`G<undefined>` は `undefined` です。`Required<{ x?: undefined }>["x"]` は `never` です。そのため標準の `Required` や `-?` を使う型エイリアスには、未確定の型変数を含まない引数だけを渡せます。`type R<T> = { [P in keyof T]-?: T[P] }` のような直接のコピーは宣言でき、結果の型が確定する `R<Profile>[K]` のキーには型変数を使えます。

[モデル](TypeLevel.lean)は 9 種類の型エイリアスについて TypeScript 7.1 の標準定義を仮定します。[同名の宣言](types/utilitiesShadow.ts)があればモジュール全体でそちらを優先します。宣言より前の参照は拒否します。Lean の証明対象はモデル内の定義です。[差分テスト](differential/type-level.mjs)では各コンパイラの標準ライブラリと有限個の適用例を照合します。

### 関数の引数と戻り値の型を取り出す

```ts
type F = (id: 1, verbose: boolean) => "ok";
export type check_p = [Parameters<F>, [1, boolean]];
export type check_r = [ReturnType<F>, "ok"];
```

先に宣言した型エイリアスが、型変数を含まない単一の関数型なら、`Parameters` は引数の型を宣言順に並べた書き換え可能なタプルを返します。引数名は代入の可否に影響しません。`ReturnType` は戻り値の型を返します。どちらも単独で使うか、一度だけ添字を続けられます。[使用例](types/functionUtilities.ts)では取り出したタプルを別のジェネリックな型エイリアスで再利用し、[反例](types/functionUtilitiesFault.ts)では引数の入れ替えや `readonly` の追加による代入可否の変化を確認できます。

標準ライブラリを仮定し、引数はスカラー型またはその union を取る固定個の必須引数に限ります。関数の型パラメータ、オーバーロード、`this`、省略可能な引数、残余引数、いずれかのユーティリティ型と同名の型宣言がある場合は判定を保留します。展開後に `never` となる引数も、厳格モードで `ReturnType` が `any` を返すことがあるため対象外です。戻り値の型には `never` を使えます。保証は宣言された型に限り、関数本体の動作は対象外です。

### リテラルの型を `typeof` で参照する

```ts
const row = ["x", -3, true, 9n, null] as const;
export type check_slot = [typeof row[1], -3];
export type check_length = [typeof row["length"], 5];
export type check_items = [typeof row[number], "x" | -3 | true | 9n | null];
```

[型クエリのモデル](TypeLevelQuery.lean)では、先にモジュール直下で `const x = literal as const;` と宣言した値のリテラル型を保ちます。要素が連続する配列は固定長の読み取り専用タプルになります。[使用例](types/typeQuery.ts)では、型エイリアスや型パラメータにも同じ名前を使った場合に `typeof x` が値を参照することを確かめます。[反例](types/typeQueryFault.ts)では、型の拡大や書き換え可能なタプルへの代入を検査します。

初期値には文字列、真偽値、10 進の安全な整数、BigInt のリテラル、またはこれらを並べた 1 段のタプルを使えます。タプルの要素には `null` も使えます。穴、スプレッド、計算を伴う初期値、前方参照、修飾名のクエリは対象外です。保証は推論された型に限り、実行時の凍結や出力した JavaScript の動作は扱いません。

### 文字列リテラルの大文字と小文字を変換する

```ts
type Events<T> = { [K in keyof T as `on${Capitalize<K & string>}`]: T[K] };
type Fields = { id: 1; title?: "Hello" };
export type check_keys = [keyof Events<Fields>, "onId" | "onTitle"];
export type check_title = [Events<Fields>["onTitle"], "Hello" | undefined];
export type check_expand = [Uppercase<"straße">, "STRASSE"];
```

[変換の例](types/stringMapping.ts)では `Uppercase`、`Lowercase`、`Capitalize`、`Uncapitalize` を有限個の文字列リテラルと `never` に適用します。`Capitalize<"ßeta">` は先頭だけが変換されて `"SSeta"` になります。`id` と `ID` が `Lowercase` により同じキーになると、値の型は union になります。[反例](types/stringMappingFault.ts)と[同名の宣言が優先される例](types/stringMappingShadow.ts)もあります。

[変換表と証明](TypeLevelString.lean)は ASCII、Latin-1、仮名や漢字の一部、特定の絵文字などを扱います。先頭のみを変換する場合は、残りの UTF-16 コード単位をそのまま保持します。広い `string` や、変換の対象に表の範囲外の文字を含む union は拒否します。Unicode 全体の変換規則は未対応です。

`Capitalize<"𐐨xx">` をこの環境で検査すると、Rust 版は `"𐐨xx"`、TypeScript 7 は `"𐐀xx"` になります。先頭の UTF-16 コード単位だけを扱う場合と、コードポイント全体を扱う場合の差です。この入力は両方の結果を未判定とします。`node proofs/differential/type-case-boundary.mjs` で差を再現できます。

### 配列と固定長タプルを変換する

[配列とタプルの例](types/sequenceUtilities.ts)では、`Readonly`、`Required`、`Partial` と型引数を直接コピーするマップ型を使います。`ReadonlyArray<T>` と `readonly T[]` のどちらでも書けます。`strictNullChecks` が有効で `exactOptionalPropertyTypes` が無効の場合、`Required` は配列の要素型から `undefined` を取り除きます。固定長タプルの必須要素に明示した `undefined` は残ります。

```ts
type Mutable<T> = { -readonly [P in keyof T]: T[P] };
export type check_array = [Required<ReadonlyArray<1 | undefined>>, readonly 1[]];
export type check_tuple = [Required<readonly [1 | undefined]>, readonly [1 | undefined]];
export type check_flip = [Mutable<readonly [false, 2]>, [false, 2]];
```

`Partial` は配列の要素型に `undefined` を加えます。[反例](types/sequenceUtilitiesFault.ts)の `Partial<never[]>` では要素型が `undefined` になります。`Partial<unknown[]>` の要素型は `unknown` のままです。空でないタプルへの `Partial` は省略可能な要素ができるため拒否します。`Required` と `-?` を使う型エイリアスには、ここでも未確定の型変数を含まない引数だけを渡せます。

直接コピーは union の枝ごとに作用します。配列やタプルでは `P in keyof T` と値の式 `T[P]` の組み合わせに対応します。`as P` と書くだけでも `-readonly` 適用後に利用できるメソッドが変わるため、配列とタプルのキー再マップは拒否します。[同名の宣言](types/sequenceUtilitiesShadow.ts)は上記 3 種類のユーティリティ型より優先します。`Array` と `ReadonlyArray` の再定義は受け付けません。

### 添字から型を取り出す

```ts
type Row = readonly ["start", 42 | undefined, true];
export type check_slot = [Row[1], 42 | undefined];
export type check_length = [Row["length"], 3];
export type check_implicit = [Row[never], Row[number]];
```

[添字の例](types/sequenceIndex.ts)では `K extends 0 | 1 | 2` の部分集合 8 通りについて `Row[K]` を検証します。特に `K = never` でも、このタプルには数値の添字シグネチャがあるため、要素型全体の union が得られます。文字列キーだけを持つ `{ x: 1 }[never]` の結果は `never` です。[反例](types/sequenceIndexFault.ts)は、タプルでも同じ結果を期待すると `"left"` を取りこぼすことを示します。

[添字の規則](TypeLevelIndex.lean)は `number`、非負の安全な整数、先頭に余分なゼロのない十進文字列、`"length"` とそれらの union を扱います。タプルでは既知の位置だけを読めます。配列の長さは `number` で、文字列リテラルでも長さは `number`、要素は `string` です。ここでは型を計算します。実行時の範囲と副作用については [`--pure-text`](Operations.ja.md) を参照してください。

## 型ガードの真偽両方を検査する

```sh
target/debug/ts-verify --type-level proofs/guards/typeGuards.ts
target/debug/ts-verify --type-guards proofs/guards/typeGuardsFault.ts
```

型ガード `function isA(x: T): x is A` には、`true` なら A に属し、`false` なら A に属さないことを求めます。
[分類の証明](TypeGuards.lean) は、対応する式で観測できる結果が 16 分類への写像で保存されることを示します。これにより T の全入力が対象になります。
[読み取り](TypeGuardsRead.lean) は、単項の公開関数すべてについて引数と対象型の対応、短絡評価が返す値、戻り値が真偽値であることも検査します。

[反例集](guards/typeGuardsFault.ts) の `Object.is(x, 0)` だけでは、型 `0` に含まれる `-0` を取りこぼします。
`!!x` で文字列を判定すると空文字列を取りこぼします。他にも `NaN`、無限大、`null`、関数参照を区別する例があります。
`Number.isNaN`、`Number.isFinite`、`Object.is` は変更されていないと仮定します。
任意のユーザー関数の呼び出し、アクセサー、構造的オブジェクト型、コメントはこのモードの対象外です。

## アサーション関数の正常復帰を検査する

```sh
target/debug/ts-verify --asserts-type proofs/objects/assertTruthyFault.ts
target/debug/ts-verify --batch --type-level --jobs 1 --json proofs/objects/assertNeverInput.ts proofs/objects/assertAlwaysThrows.ts
```

`asserts` で指定した条件は正常に戻ったときに成立する必要があります。先に宣言した非公開の型ガードには真偽両方の正しさを要求します。
[検証定理](AssertionsType.lean) は、入力が一つでも存在するか、正常に戻る入力があるかも示します。
入力が空の場合と、入力があっても必ず例外を投げる場合は、どちらも正常復帰時の条件が空虚に成立します。

| 宣言 | 入力が存在する | 正常に戻る入力がある |
| --- | --- | --- |
| [assertUnreachable](objects/assertNeverInput.ts) | いいえ | いいえ |
| [isImpossible](objects/assertAlwaysThrows.ts) | はい | はい。`false` を返す |
| [assertImpossible](objects/assertAlwaysThrows.ts) | はい | いいえ |

バッチとハーネスの `predicate_inputs` と `normal_returns` は宣言順です。後者はアサーション関数とその補助関数について記録します。
出力 JS も検証するときは `--asserts` を使います。`--type-level` と `--asserts-type` は TS 原文だけを使います。

## オーバーロードと実装を検査する

```sh
target/debug/ts-verify --type-level proofs/overloads/route.ts
target/debug/ts-verify --overload-type proofs/overloads/shadow.ts
```

[ソース検証](OverloadType.lean) はそれぞれの単項シグネチャに入力が存在することを確認します。実装は公開シグネチャに含まれない入力も含め、宣言した入力域全体を検証します。複数のシグネチャに当てはまる入力では、該当するすべての戻り値の仕様を要求します。

[shadow.ts](overloads/shadow.ts) は最初の引数型が `unknown` です。3 番目では `0` に対して `bigint` を約束しながら数値の `0` を返します。4 番目では `object` に対して `string` を約束しながら、渡された関数をそのまま返します。どちらにも反例が出ます。オブジェクトと関数は参照で表します。[境界テスト](OverloadTypeTests.lean) には `NaN`、符号付きゼロ、任意の関数参照も含めています。出力 JS も検証する場合は `--overload` を使います。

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
"$v" --type-level proofs/generics/pairType.ts
"$v" --generic proofs/generics/choose.ts
"$v" --type-level proofs/generics/mixed.ts
"$v" --generic proofs/generics/calls.ts
"$v" --type-level proofs/generics/callsFault.ts
```

1 番目、3 番目、最後のコマンドは反例を含み、終了コードは 1 です。`--generic-type` はソース上の戻り値を、`--generic` は加えて出力 JS との一致を検査します。型引数と値引数が 1 個ずつの純粋関数と、それぞれ 2 個の純粋関数に対応します。[同じファイル](generics/mixed.ts)に両方を書けます。型引数は制約内の任意の値集合です。型引数が和・積の中に正に出現するため、違反があれば空集合か入力だけを含む集合でも再現できることを [Lean](GenericFunction.lean) で証明しています。すべての集合を TypeScript の型構文で書けるとは限りません。

たとえば [signedZero.ts](generics/signedZero.ts) の `stabilize` は `-0` に対して `0` を返します。TypeScript のリテラル型 `0` と `-0` には相互に代入できます。Lean のモデルは `Object.is` と同様に符号を区別するため、`-0` だけを含む集合を型引数に選ぶと `stabilize` と `forwarded` が仕様に違反します。`number` を返す `widened` は仕様を満たします。この反例が示すのはモデル上の値集合に対する違反です。

[2 引数の例](generics/choose.ts)では `x ?? y` の結果が `T | U` に入ることを[証明します](GenericPair.lean)。[誤った関数](generics/chooseFault.ts)の `swapped` は型引数をそれぞれ `"a"` と `"b"` にすると `"b"` を返し、戻り値の宣言 `T` に違反します。2 引数専用の指定は `--generic-pair-type` と [`--generic-pair`](GenericPairMachine.lean) です。

[単項関数の呼び出し](generics/calls.ts)では `return wrap(x)` のように引数をそのまま渡せます。呼び出しに循環がなく、ファイル内の全関数が単項である場合に限ります。[誤った例](generics/callsFault.ts)の `through(0n)` は `wrap` を経て `forged` に到達し、`1n` を返します。型引数が `0n` の場合にこの 3 関数を反証し、戻り値を `bigint` と宣言した `broad` は証明できます。反例には[呼び出し経路](GenericCallTrace.lean)が付きます。プリミティブ入力の JS 検査では[実行時の経路](GenericCallTraceMachine.lean)も確認します。

[実行の証明](GenericFunctionMachine.lean)ではプリミティブ入力について、出力の読取り、関数の呼び出し、外部状態不変、空のアクセス履歴を結び付けます。オブジェクトや関数の参照は型検証用のモデルだけで扱い、プロパティや呼び出しを許しません。通常の関数に値の仕様を付ける場合は [`--pure`](README.ja.md#副作用のない関数から始める) を使います。

### ジェネリック関数で `object` を使うときの注意

[型モデル](Assertions.lean)の `object` が許す値は、オブジェクトと関数の参照です。TypeScript が呼び出しを受理しても、渡した値がこの範囲に入るとは限りません。

```ts
function both<T extends object, U extends object>(x: T, y: U): U {
    return x && y;
}
const expected = { ok: true };
const actual: typeof expected = both<Number, typeof expected>(-0, expected);
```

型アサーションを使わずに両コンパイラでこの呼び出しが通ります。実行すると `actual` は `-0` で、`actual.ok` は `undefined` です。[境界の証明](GenericPairBoundary.lean)は、モデルで許された全入力で `both` が第 2 引数を返すことと、第 1 引数が `-0`、空文字列、`false` の場合は許容範囲を外れて第 1 引数を返すことを示します。[呼び出し側](generics/boxedClient.ts)の型検査と実行は `node proofs/differential/generic-boxed.mjs` で再現できます。これらの 3 例は証明の件数に含めません。

### 入力が存在するかの確認

[入力の境界例](generics/emptyDomain.ts)では 5 関数すべてが戻り値の仕様を満たします。このうち 3 関数は許される入力が 1 つもないため、全称命題が空虚に成立します。たとえば `impossible<T extends never>(x: T): T` は `1n` を返しても合格します。一方、同じ制約でも `optional` の引数 `T | undefined` には `undefined` を渡せます。

```sh
target/debug/ts-verify --type-level proofs/generics/emptyDomain.ts
target/debug/ts-verify --batch --type-level --json proofs/generics/emptyDomain.ts proofs/generics/emptyForward.ts
```

`proved vacuously` は許された入力が存在しないことも証明できた場合に表示されます。仕様が成立しているので終了コードは 0 です。バッチの `generic_inputs` はソース順で、上の 5 関数なら `[false, false, true, false, true]` です。入力を必須とする CI では成功に加えて `empty_generic_domains == 0` を条件にできます。

[判定の証明](GenericFunction.lean)は、ある型引数と値の組が引数の型を満たすことと、計算される真偽値が `true` になることの同値を示します。引数の型に型変数が正の位置でしか現れないため、型引数を上限まで広げても、もとの入力は受理されます。上限での判定には値の分類だけを使えます。証明書には関数ごとに `HasInput` またはその否定を含めます。これはモデル内で少なくとも 1 組を選べるかを表します。すべての型引数に値があるとは限りません。

## 保証の境界

証明対象は Lean に記述した規則のもとでのソースと仕様の関係です。Rust コンパイラ全体、TypeScript の全型規則との一致、JS エンジン自体の正しさは未証明です。[差分テスト](differential/README.md)では Rust 版と TypeScript 7 に別々の検査式を渡し、モデルのずれを探します。コンパイラの成功や有限個のテストの一致だけで証明を成立させることはありません。
