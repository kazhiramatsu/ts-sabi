# TypeScript ファイルを Lean で検証する

`ts-verify` は、対応する構文で書かれた TypeScript ファイルやローカルのモジュール群を対象に、公開・非公開の全関数が明示した仕様を全入力で満たすかを検証します。型検査と構文解析にはこのリポジトリの Rust 実装を使い、証明は Lean 4 のカーネルで検査します。検証に Python、Node.js、Mathlib は不要です。

[出力 JS、状態、副作用、非同期処理の証明](Operations.ja.md) に実行規則、モードごとの前提、証明書の例があります。[検証ハーネスと KPI](harness/README.ja.md) は回帰検査と性能比較の手順です。任意の差分テストと、別プロジェクトで出力 JS を再検証する [javascript-lean 連携](interop/README.md#日本語) には Node.js を使います。

## 試す

Rust と elan を用意し、リポジトリ直下で実行します。Lean のバージョンは [lean-toolchain](lean-toolchain) で固定しています。

```sh
cargo build --locked --release -p tsc-rs-cli
cargo build --locked -p tsc-rs-verify
target/debug/ts-verify proofs/program.ts
```

自分のファイルでは、関数名に `_ensures` を付けた仕様関数を同じファイルに書きます。元の引数を同じ順・同じ型で受け取り、最後の引数に戻り値を指定します。

```ts
export function magnitude(x: bigint): bigint {
    return x < 0n ? -x : x;
}

function magnitude_ensures(x: bigint, result: bigint): boolean {
    return result >= 0n && (result === x || result === -x);
}
```

例を `example.ts` として保存した場合は、次のコマンドで証明書を作成し、現在のソースと照合できます。

```sh
target/debug/ts-verify --require-source example.ts --emit target/example.lean
target/debug/ts-verify --require-source example.ts --replay target/example.lean
```

既定では Lean がソースから全ての実装と仕様を直接読み取り、Rust 側が生成した式との一致を任意の引数について検査します。`--require-source` でこの条件を明示できます。1 件でも読み取れなければ証明書を出力せず、終了コード 2 を返します。`--allow-translation` を明示した場合に限り、直接読み取れない関数は Rust が変換した式で検証し、該当する関数名を表示します。両者が異なる結果を返す場合は、どちらのモードでも未判定です。

`--emit` は既存ファイルを上書きしません。証明書はコメントを含むソースの全バイトを復元可能な形で含みます。公開範囲には注意してください。`--replay` は生成時と同じモードで使います。ソースから証明を再生成し、検査後に証明書とバイト単位で照合します。受け取った Lean ファイルや TypeScript コードの実行は行いません。

| 終了コード | 意味 |
| --- | --- |
| 0 | 全関数について指定した検証条件が成立しました。 |
| 1 | 少なくとも1つの関数で Lean が反例を確認しました。他の関数は未判定の場合があります。 |
| 2 | 未判定です。仕様漏れ、型エラー、未対応の構文、証明探索の失敗、証明書の不一致などが該当します。 |

ビルドの通過条件には終了コード 0 を使います。型述語 `x is T` では型述語自体が仕様です。真の場合に限り入力が `T` に属するという同値関係を確認します。

反例では、実装の評価が失敗した場合、戻り値を渡した仕様の評価が失敗した場合、仕様が偽を返した場合を区別します。[Judgment.lean](Judgment.lean) で各判定の意味を証明し、複数の反例があれば全件の証明の依存先を検査します。

反例が見つかっても、ほかの関数の証明を続けます。例えば [broken.ts](broken.ts) では、補助関数 `successor` は証明済み、残る3関数には反例があります。[Assessment.lean](Assessment.lean) を使って、各宣言に証明済み・反例あり・未判定のいずれかが一意に対応することを確認します。すべて判定できた場合は、証明書の `source_decided` が「全件が証明済み」と「ファイル全体が仕様を満たす」の同値性を示します。反例がなく、未判定が残る場合は終了コード 2 です。

Lean の起動には `-j1` を指定し、ハーネスとバッチの既定の同時実行数も 1 にしています。複数の Rust テストから同時に Lean を起動しないよう、テスト時は `RUST_TEST_THREADS=1` を指定してください。

## 型の仕様から始める

[`--type-level` の使い方](Types.ja.md)では、型の相互代入、条件型と `infer`、変性、ジェネリック関数の戻り値を検証します。出力 JS も照合するジェネリック関数には `--generic` を使います。

```sh
target/debug/ts-verify --type-level proofs/types/conditional.ts
target/debug/ts-verify --type-level proofs/variance/methods.ts
target/debug/ts-verify --generic proofs/generics/generic.ts
```

## 副作用のない関数から始める

`--pure` は型と仕様を TypeScript から読み、計算をコンパイラが出力した JS から読み直します。全関数について、全ての実行経路で外部へのアクセスがないことを証明します。仕様の成否は別に判定します。

```sh
target/debug/ts-verify --pure proofs/runtime/pure.ts --emit target/Pure.lean
target/debug/ts-verify --pure proofs/runtime/pure.ts --replay target/Pure.lean
target/debug/ts-verify --project --pure proofs/project/main.ts
target/debug/ts-verify --pure proofs/recursion.ts
target/debug/ts-verify --pure-text proofs/pureText/length.ts
target/debug/ts-verify --pure-text proofs/pureText/guarded.ts
target/debug/ts-verify --pure-text proofs/pureText/first.ts
target/debug/ts-verify --pure-text proofs/pureText/guardedIndex.ts
target/debug/ts-verify --harness --pure --jobs 1 --json
```

[入力の絶対値を求める例](runtime/pure.ts) では、`bigint | null | undefined` の全入力を対象に、非公開の補助関数を含めて検証します。[検証に失敗する例](runtime/pureFault.ts) は外部状態を更新しませんが、ゼロを渡すと、呼び出し先が無視する引数の評価中に例外が起きます。`--pure` でも終了コードは 1 です。

[再帰で和を求める例](recursion.ts) は `bigint` の引数 1 個について帰納法で証明します。`n <= 0n` で終了し、再帰呼び出しには `n - 1n` を渡します。各入力に十分なスタックがあると仮定します。

再帰を使わず文字列の `.length` や範囲内の添字を読む場合は `--pure-text` を使います。外部状態からの独立性を保証する範囲は、TS の宣言型に属する全入力です。[guarded.ts](pureText/guarded.ts) では短絡評価により `null` のときに読み取りを避けます。[first.ts](pureText/first.ts) は空文字列で `text[0]` を避け、[guardedIndex.ts](pureText/guardedIndex.ts) は `typeof` と長さを確認してから先頭の UTF-16 コード単位を読みます。`--pure-text proofs/pureText/fault.ts` では「長さは必ず正」という仕様に対する反例として空文字列が見つかり、終了コードは 1 です。[純粋性の範囲](Operations.ja.md#外部状態からの独立性) を確認してください。

## テンプレート文字列と TSX を試す

```sh
target/debug/ts-verify --require-js proofs/rawTemplate.ts
target/debug/ts-verify --jsx-contracts proofs/jsx/contracts.tsx
target/debug/ts-verify --jsx proofs/jsx/bodyContracts.tsx
target/debug/ts-verify --jsx --emit-js target/render.js proofs/jsx/render.tsx --emit target/render.lean
target/debug/ts-verify --jsx --match-js target/render.js proofs/jsx/render.tsx --replay target/render.lean
```

[文字列の例](rawTemplate.ts) では `String.raw` がバックスラッシュとその後の文字を保持することを検証します。[TSX の例](jsx/render.tsx) は独自のファクトリ `h` を使います。Lean は属性の上書き、子の評価順、フラグメントを含めて、全ての `bigint` 入力で結果が `22n * x + 50n` になることを証明します。保存した JS と証明書の照合には最後のコマンドを使います。出力先には新しいファイル名を指定してください。[対応する TSX の範囲](Operations.ja.md) はファクトリと属性の形を限定しています。

[各コンポーネントの仕様](jsx/contracts.tsx) も検証するには、各関数の直後に `_ensures` を書きます。`--jsx-contracts` は描画関数に加えて、使用されていないコンポーネントも全て検証します。`--jsx` と `--batch` はこの形式を自動判定します。

[reducerContracts.tsx](jsx/reducerContracts.tsx) には子の値を重み付きで集計するファクトリと、入れ子のコンポーネントの仕様があります。従来の非厳格な JS スクリプトの検証には `--js-with proofs/scripts/inherited.js` を使います。こちらは個別の状態遷移を扱います。

## CommonJS のモジュール群とオーバーロード

```sh
target/debug/ts-verify --namespace --project proofs/namespace/project/shop.ts
target/debug/ts-verify --batch --jobs 1 --project --namespace proofs/namespace/project/shop.ts
target/debug/ts-verify --commonjs --project proofs/commonjs/project/app.ts
target/debug/ts-verify --batch --jobs 1 --project --commonjs proofs/commonjs/project/app.ts
target/debug/ts-verify --overload proofs/overloads/route.ts
```

[CommonJS の入口](commonjs/project/app.ts) から同じディレクトリの `import alias = require("./name.js");` をたどり、全ファイルの実装と仕様、出力 JS を照合します。2 経路から参照される [amounts.ts](commonjs/project/amounts.ts) は 1 回だけ数えます。[bill.ts](commonjs/project/bill.ts) を入口にすると、依存先の非公開関数と呼び出し元の反例をそれぞれ返します。

[オーバーロードの例](overloads/overlap.ts) では、公開した各シグネチャの引数型に属する全ての値について、実際の戻り値が対応する戻り値型に属することを検証します。実装シグネチャも別に数えます。複数の宣言に適合する入力は、その全ての仕様を満たす必要があります。

## 宣言ファイルから取り込む型を検証する

```sh
v=target/debug/ts-verify
"$v" --import-types --emit-js target/invoice.mjs proofs/imports/invoice.ts proofs/imports/types.d.ts --emit target/Invoice.lean
"$v" --import-types --match-js target/invoice.mjs proofs/imports/invoice.ts proofs/imports/types.d.ts --replay target/Invoice.lean
"$v" --batch --jobs 1 proofs/imports/invoice.ts proofs/imports/fault.ts
```

[`invoice.ts`](imports/invoice.ts) は `import("./types.js").Count` や `Types.Nested.Rate` を型注釈に使います。`--import-types` は指定した実装と [`types.d.ts`](imports/types.d.ts) だけを同じ一時ディレクトリに置き、検証器のコンパイラ設定で型検査と出力を行います。宣言ファイルは別のディレクトリからも指定できます。`--batch` は実装と同じ場所の `types.d.ts` を選びます。

証明は `./types.js` が指定の宣言ファイルに解決されることを前提とします。検証器はコピー前に実装の元のディレクトリを調べます。`types.ts` または `types.tsx` がある場合、そのファイルが `types.d.ts` より優先されるため、実装自身の場合も含めて検証を拒否します。この確認ではファイルへのリンクをたどり、大文字と小文字の区別はファイルシステムに従います。

[Lean の証明](ImportTypeProgram.lean)は宣言元、型消去後の関数一覧、全ての `bigint` 入力での仕様を結び付けます。非公開の `addFee` も対象です。[反例](imports/fault.ts)では `price(1n)` の期待値が `2n`、実際の値が `3n` です。この場合も反例の証明書を保存できます。検証済み JS は出力されません。

## UMD ライブラリの公開 API を検証する

```sh
target/debug/ts-verify --umd proofs/umd/toolkit.ts proofs/umd/toolkit.d.ts
target/debug/ts-verify --batch --jobs 1 proofs/umd/equals.ts proofs/jsx/contracts.tsx
```

[宣言ファイル](umd/toolkit.d.ts) と [実装スクリプト](umd/toolkit.ts) を個別に型検査します。Lean は宣言と実装、出力 JS の 3 ファイルを読み、公開名、引数の数、分岐ごとの公開先、非公開関数を含む全ての計算関数の仕様を検証します。バッチでは同じディレクトリの同名の `.d.ts` を読みます。[実行環境に置く仮定](Operations.ja.md) も確認してください。

## 生成した JavaScript も検証する

```sh
target/debug/ts-verify --require-js proofs/annotated.ts
target/debug/ts-verify --emit-js target/unique.mjs --require-unique --require-total-spec proofs/unique.ts --emit target/EmittedCertificate.lean
target/debug/ts-verify --match-js target/unique.mjs --require-unique --require-total-spec proofs/unique.ts --replay target/EmittedCertificate.lean
target/debug/ts-verify --require-js --equivalent proofs/unique.ts proofs/versions/refactor.ts
target/debug/ts-verify --require-js --refines proofs/versions/bounded.ts proofs/versions/increment.ts
```

Rust コンパイラでコメントを取り除いた ESNext モジュールを出力します。コードを実行せずに JavaScript として構文を再検査し、[JavaScript.lean](JavaScript.lean) が全ての関数、仕様、型ガードを読み直します。公開範囲、宣言の順番、関数とアローの区別、引数の順番と本体を照合します。出力時に消える引数・戻り値の型とローカル変数の型注釈には TypeScript の情報を使います。証明書には両方の原文が入り、`javascript_invocation` と `javascript_verdict` は失敗時を含め任意の呼び出しで結果が一致することを示します。

仕様に関するオプションより前に、次のいずれかを指定します。

| オプション | 動作 |
| --- | --- |
| `--require-js` | 毎回、新たに生成した JavaScript を検証します。 |
| `--emit-js NEW.mjs` | 検証に成功した場合だけ、新しい `.mjs` または `.js` ファイルに保存します。 |
| `--match-js FILE.mjs` | 手元のファイルと新たな出力をバイト単位で照合します。空白だけの変更も不一致となります。 |

不一致の終了コードは 2 です。反例が出た場合は 1 で、反証の証明書を保存できます。いずれのオプションも全ての関数をソースから直接検証します。

[JavaScriptClient.lean](JavaScriptClient.lean) は、外部からの呼び出しのたびに、実際の出力で名前が公開されているかを確認します。[Emitted.lean](examples/Emitted.lean) は任意の初期値から目標に達するまで `next` を呼ぶ例で、呼び出し履歴全体と最終値を証明します。[JavaScriptIteration.lean](JavaScriptIteration.lean) はこうした繰り返しの停止と呼び出し回数の上限を扱います。

2版の比較にも `--require-js` を指定できます。同値性では公開名の集合の一致、仕様の保存では旧版の全公開名が残っていることを検証します。[JavaScriptPublic.lean](JavaScriptPublic.lean) は外部から呼び出す側の証明を引き継ぎます。関数の本体が同じでも、公開されなくなった場合は検出します。

対象は実際の ESNext 出力をモデルの意味論で解釈した結果です。JavaScript 構文の妥当性、通常の組み込み関数、宣言どおりの入力を仮定します。コンパイラのあらゆる出力設定や JavaScript エンジンの実装自体の正しさは対象外です。実行規則と評価器を結ぶ証明については [JSCert と JSRef の調査メモ](JSCert.ja.md) も参照してください。

## 入口と依存ファイルをまとめて検証する

```sh
target/debug/ts-verify --project proofs/project/main.ts
target/debug/ts-verify --project --emit-js-dir target/fee-js --require-unique --require-total-spec proofs/project/main.ts --emit target/ProjectCertificate.lean
target/debug/ts-verify --project --match-js-dir target/fee-js --require-unique --require-total-spec proofs/project/main.ts --replay target/ProjectCertificate.lean
target/debug/ts-verify --project --require-js proofs/project/broken.ts
```

[main.ts](project/main.ts) は小売価格から基準価格を引いて手数料を計算します。どちらの価格も [amount.ts](project/amount.ts) の共通関数を使います。4関数にそれぞれ仕様があり、任意の `bigint` 入力で手数料は `1n` になります。最後の [broken.ts](project/broken.ts) は引き算の順序を逆にした反例です。入口から到達しないファイルは検証対象に入りません。

各ファイルの先頭で `import { retail } from "./retail.js";` のように、同じディレクトリの `.ts` ファイルを `.js` 拡張子で指定します。末尾のセミコロンが必要です。ファイル名の拡張子以外の部分には半角英数字と `_`、2文字目以降には `-` も使えます。通常ファイルのみを扱い、循環、名前付き取り込みの別名、既定の取り込み、型専用や副作用だけの取り込み、再エクスポート、外部パッケージ、独自のモジュール解決設定は対象外です。実装と対応する仕様は同じファイルに置き、値と型の名前はプロジェクト全体で一意にします。型エイリアスはファイル内だけで使えます。

単独の名前空間インポート `import * as prices from "./prices.js";` も使えます。`prices.addTax(x)` のようにドットの両側を空けず、直接呼び出してください。メソッドの取り出し、動的キー、同名の引数やローカル変数は拒否します。[ProjectAccess.lean](ProjectAccess.lean) は呼び出しを解決したときに受け手とドットだけが取り除かれることを確認します。`project_qualified` と `emitted_qualified` は参照元のトークン列と公開元の一意性を示します。[2 段の呼び出し](project/qualifiedChain.ts) と[計算違いの例](project/qualifiedBroken.ts) が試せます。

```sh
target/debug/ts-verify --project --require-ecma --require-unique --require-total-spec proofs/project/qualifiedChain.ts
```

関数の宣言時に `export` を付ける方法と、同じファイルに `export { f, g };` と列挙する方法が使えます。[prices.ts](project/prices.ts) では宣言前に公開名をまとめ、[listed.ts](project/listed.ts) では宣言後に公開しています。[LocalExports.lean](LocalExports.lean) が各公開名に対応するローカル宣言を確認し、重複と未宣言の名前を拒否します。

まず対象ファイル群をそのまま型検査し、結合後のソースも別に型検査します。[ProjectModule.lean](ProjectModule.lean) は原文から取り込み文を読み直し、[ProjectGraph.lean](ProjectGraph.lean) は入口から到達できるファイルだけが過不足なく含まれることを示します。[ProjectProgram.lean](ProjectProgram.lean) はファイルごとの型情報で読み取った関数と結合後の関数を照合します。別ファイルへの呼び出しには、相手が公開しており、呼び出し元が直接取り込んだ名前が必要です。これらを `project_checked` で確認し、`project_typed` で非公開の補助関数を含めた全関数を証明します。仕様の両オプションを付けて全件に成功した場合、`project_decision` が任意の候補に対して、実際の戻り値と一致するときに限り仕様が真を返すことを示します。

[ProjectCoverage.lean](ProjectCoverage.lean) は全ての宣言を検証項目に対応付けます。検証に成功すると、証明書の `project_implementation` から、実装と同じファイルに対応する仕様があり、入力型の全ての値で戻り値が仕様を満たすことを導けます。

### JavaScript 一式を保存・照合する

`--project` の後、仕様に関するオプションの前に次のいずれかを指定します。毎回、取り込み文を保持した ESNext モジュールを生成して検証します。証明書には各モジュールの名前、ソースと出力の全文が入ります。

| オプション | 動作 |
| --- | --- |
| `--require-js` | 一時ディレクトリ内の出力を検証します。 |
| `--emit-js-dir NEW_DIR` | 検証成功後にディレクトリを新規作成し、到達可能な各モジュールの `.js` ファイルを保存します。 |
| `--match-js-dir DIR` | 新たな出力と全ファイルの名前、内容をバイト単位で照合します。ファイルの過不足や内容の違い、サブディレクトリ、シンボリックリンクがあると終了コード 2 を返します。 |

管理下にある既存の親ディレクトリを使い、証明書は JavaScript の出力先の外に保存してください。既存の出力ディレクトリやファイルは上書きしません。1ファイルずつ書き込むため、入出力エラーで一部だけ残る場合があります。検証中にほかのプロセスからパスを変更せず、終了コード 0 を確認してから出力を使います。上の例は `--replay` も併用しているので、出力から消えるコメントだけを変更した場合も検出できます。

[ProjectJavaScript.lean](ProjectJavaScript.lean) で取り込み先、公開名と本体を、[ProjectOutput.lean](ProjectOutput.lean) で各呼び出しの結果と型ガードの一致を確認します。[ProjectOrigin.lean](ProjectOrigin.lean) を使った証明書の `emitted_each` から、検証に成功した JavaScript の任意の定義を元の宣言と検証項目までたどれます。

### Lean から入口の関数を呼ぶ

[プロジェクトの呼び出しモデル](ProjectClient.lean) で外部から要求できるのは、入口が公開している実装と型ガードです。`retail.js` が公開する `retail` を `main.ts` 内で取り込んでも、`main.js` 経由では呼べません。この制約は入口を通した呼び出しに適用されます。依存ファイルへの直接アクセスを制限する機能はありません。

上の手順で自分が生成した `ProjectCertificate.lean` をコンパイルし、[examples/Project.lean](examples/Project.lean) から読み込むには、リポジトリ直下で次のコマンドを実行します。

```sh
(
  cd proofs &&
  export LEAN_PATH="$PWD/../target" &&
  lean -j1 -DwarningAsError=true --root=../target -o ../target/ProjectCertificate.olean ../target/ProjectCertificate.lean &&
  lean -j1 -DwarningAsError=true examples/Project.lean
)
```

`Example.Fee.fees` は任意の有限長の入力列で、入力順に毎回 `1n` が返り、合計が入力件数だけ増えることを証明します。`reject_after_fee` は `fee` の呼び出しに成功した後でも非公開名への要求が拒否されることを示します。

### プロジェクトの変更前後を比較する

```sh
target/debug/ts-verify --project --equivalent proofs/project/main.ts proofs/project/reordered.ts
target/debug/ts-verify --project --require-js --refines proofs/project/main.ts proofs/project/reordered.ts
target/debug/ts-verify --project --require-js --equivalent proofs/project/main.ts proofs/project/hidden.ts
```

[ProjectVersion.lean](ProjectVersion.lean) は非公開の補助関数を含む到達可能な全ての実装と型ガードを名前で対応付けます。`--equivalent` はシグネチャと動作の一致に加えて入口の公開名の集合が等しいことを検証します。`--refines` は旧版の名前と入口の公開名を維持し、任意の型付き候補について、新仕様が受理すれば旧仕様も受理することを確認します。補助関数を追加できます。`--require-js` の併用で [ProjectVersionOutput.lean](ProjectVersionOutput.lean) が両版の出力も検査します。

[reordered.ts](project/reordered.ts) は読み込み順を変えて、引き算を負の値の足し算に書き換えています。最初の2コマンドはどちらも成功します。[hidden.ts](project/hidden.ts) では手数料の値は同じでも、入口から `fee` を呼べなくなります。最後のコマンドは TypeScript と JavaScript の双方でこの変更を検出し、終了コード 1 を返します。

## 仕様から戻り値が一意に決まるかを調べる

```sh
target/debug/ts-verify --require-unique proofs/unique.ts --emit target/unique.lean
target/debug/ts-verify --require-unique proofs/unique.ts --replay target/unique.lean
target/debug/ts-verify --require-unique proofs/ambiguous.ts
```

`--require-unique` は全関数をソースから直接検証し、さらに同じ入力に対して仕様が異なる2つの結果を許さないことを証明します。[unique.ts](unique.ts) の絶対値の例では、戻り値が非負で、入力かその符号を反転した値に等しいことが条件です。[uniqueData.ts](uniqueData.ts) はレコード、文字列リテラルの共用体、`undefined` を含む型、空配列を扱います。

成功時の証明書には `source_unique : Source.UniquelySpecified sourceText` が入ります。[Specification.lean](Specification.lean) を使う `source_exact` により、宣言型を満たす任意の候補について、仕様が正常に真を返すことと実際の戻り値に一致することが同値になります。不正解の候補を渡しても必ず仕様が正常終了するかは別の性質です。値の等しさはモデル上で判定します。`NaN` 同士は等しく、`-0` と `+0` は異なります。配列では要素の並びを、レコードでは宣言したフィールドを比較します。オブジェクトの参照の同一性は扱いません。

[ambiguous.ts](ambiguous.ts) は通常の検証に成功します。上の最後のコマンドでは終了コード 1 になります。「非負」という条件は `0n` と `1n` を許し、`result === 0` は負と正のゼロを許します。`id` だけを指定すると異なるラベルも許されます。どの反例でも同じ入力に対し、異なる2つの値が宣言型と仕様を満たすことを検査します。[looseData.ts](looseData.ts) には配列や共用体の反例もあります。実装が仕様を満たさない場合は、その反例を報告し、仕様が複数の答えを許すかどうかは判定しません。

## 仕様自体がどの候補でも真偽値を返せるかを調べる

```sh
target/debug/ts-verify --require-total-spec proofs/ambiguous.ts
target/debug/ts-verify --require-unique --require-total-spec proofs/results.ts
target/debug/ts-verify --require-total-spec proofs/partialSpec.ts
```

`--require-total-spec` は、実装から返ることのない候補を含む全ての型に合う引数について、仕様自体の正常終了を確認します。誤った候補で `false` を返すのは正常です。1つ目の例では、複数の答えを許す仕様も全域性の検査には合格します。[TotalSpecification.lean](TotalSpecification.lean) から生成する `source_callable` は、実装・仕様・型述語を含む全宣言について結果が得られることを保証します。

2つのオプションを併用すると、任意の候補について、実装の答えと一致するときに限り仕様が `true` を返し、それ以外は `false` を返すことを `source_decision` で証明します。[results.ts](results.ts) では、商と余りを含む戻り値が満たすべき復元式と余りの範囲・符号から一意性を導きます。被除数がゼロの場合も [DivisionResult.lean](DivisionResult.lean) で扱います。

最後の [partialSpec.ts](partialSpec.ts) は通常の検証と一意性の検証を通ります。全域性の検証では終了コード 1 です。実装の引数の後に候補を加えた反例を示し、ゼロ除算、数値変換の失敗、空文字列の範囲外アクセスを区別します。範囲外の添字読み取りは JavaScript では `undefined` を返す場合も、このモデルでは検証上の失敗として扱います。

[ambiguousLimits.ts](ambiguousLimits.ts) は逆に、仕様の評価が全候補で正常終了しても答えが一意でない例です。空文字列と最大長の文字列の両方を許す場合や、入力が最大長のときだけ真偽値の両方を許す場合を検出します。[Alternative.lean](Alternative.lean) は検証済みの関数で一意性が成り立たない場合に、同じ入力で仕様が受け入れる実際の値と、実装が返さない別の値が存在することを証明します。

[partialLimits.ts](partialLimits.ts) も実装と一意性の検証を通ります。例えば `clear` は常に空文字列を返します。仕様が候補に `"!"` を連結してから空文字列かを確認すると、最大長の候補で連結に失敗します。`guarded` は空文字列と確認できたときだけ連結するため、全候補で安全です。[BoundaryFault.lean](BoundaryFault.lean) の `HasPostFault.different` は、検証済みの実装が同じ入力で返す値と、仕様の評価を失敗させる候補が異なることを示します。

[SpecificationAudit.lean](SpecificationAudit.lean) が一意性と全域性の結果一覧を元の宣言と対応付けます。同じファイル内に反例があっても、両条件が証明済みの関数は `source_pair_decision` から正解の判定を取り出せます。[partialSpec.ts](partialSpec.ts) では `safe` がその例です。

[uniqueArrays.ts](uniqueArrays.ts) では配列の長さと任意の位置の値から、結果の配列全体が一意に決まることを [ArrayContract.lean](ArrayContract.lean) で確認します。[concat.ts](concat.ts) の `combine([], [0n, 0n])` には `[0n, 0n]` と `[0n, 1n]` の両方が許されます。各要素の存在だけを条件にしていると、重複の回数が決まらないためです。

## 変更前後の実装を比較する

```sh
target/debug/ts-verify --equivalent proofs/unique.ts proofs/versions/refactor.ts --emit target/EquivalentCertificate.lean
target/debug/ts-verify --equivalent proofs/unique.ts proofs/versions/refactor.ts --replay target/EquivalentCertificate.lean
target/debug/ts-verify --equivalent proofs/versions/preserveZero.ts proofs/versions/eraseSign.ts
```

`--equivalent` は両ファイルを別々に型検査し、双方の全関数が各自の仕様を満たすことをソースから証明します。さらに、同名の実装が同じ引数型・戻り値型をもち、全入力で同じ値を返すことを [Equivalence.lean](Equivalence.lean) で検証します。型述語では受け付ける入力の範囲と、その範囲での真偽値を比較します。公開・非公開を問わず、関数の追加や削除も差になります。`export` の有無や、仕様が実際には返らない値も許すかどうかは比較しません。型はモデル内の表現で比較するため、レコードの共用体ではバリアントの並び順も一致させてください。

[refactor.ts](versions/refactor.ts) では、宣言順、引数名、分岐や計算式、仕様の記述を変えています。成功すると `source_equivalent` が5関数すべての同値性を、`source_replacement` が任意の型に合う呼び出し列の各中間値と最終結果の一致を保証します。後者では [EquivalentPipeline.lean](EquivalentPipeline.lean) が、すべての初期入力で使える対応先を関数名から一意に特定します。

ループと再帰を含む変更には [IterationComparison.lean](IterationComparison.lean) の帰納法も使います。[conditionalLoops.ts](conditionalLoops.ts) と [forOf.ts](versions/forOf.ts) ではループ構文と更新条件を、[recursion.ts](recursion.ts) と [recurrences.ts](versions/recurrences.ts) では再帰式と呼び出し元を比較できます。

[Client.lean](Client.lean) は過去の結果を保持し、結果に応じて次の関数や引数を選べる呼び出し元を Lean 上で表現します。`source_clients` は型に合う任意の有限な呼び出しで、引数と結果の履歴が各仕様を満たすことを示します。`--require-unique` の `source_client_exact` はその逆も示します。2ファイルの比較が成功すると `source_preserves_client` で、引数・型述語の応答・最終結果を含む履歴全体が保存されます。[Dispatch.lean](examples/Dispatch.lean) は `isText` の結果に応じて `magnitude` を呼び出すかどうかを決め、最後に `next` を呼ぶ例です。呼び出し元は Lean で記述するため、未検証の TypeScript コードへの保証は含みません。

[ClientLogic.lean](ClientLogic.lean) では、各仕様が許すすべての戻り値について呼び出し元の条件を確認し、`source_property` で実際の実行に適用できます。[WeakContract.lean](examples/WeakContract.lean) は [ambiguous.ts](ambiguous.ts) の `nonnegative` を2回呼び、その和に1を加えた結果が必ず正だと示します。入力を両方ともゼロとしたとき、仕様だけから結果が1に限られるとは結論できないことも証明しています。`--require-unique` が成功した場合は `source_property_iff` が実行結果との同値性を保証します。

最後の例では、どちらの仕様も正負のゼロを許します。入力 `-0` に対し [preserveZero.ts](versions/preserveZero.ts) は `-0`、[eraseSign.ts](versions/eraseSign.ts) は `+0` を返すため、終了コード 1 で差を報告します。探索で得た入力は [ComparisonProof.lean](ComparisonProof.lean) を使って再検査します。差を示す入力が見つからず全入力での一致も証明できない場合、または一方のファイルの仕様検証が通らない場合は、終了コード 2 です。証明書には両ファイルの全内容が含まれます。

## 元の仕様に基づく証明を変更後も使えるか調べる

```sh
target/debug/ts-verify --refines proofs/versions/bounded.ts proofs/versions/increment.ts --emit target/RefinementCertificate.lean
target/debug/ts-verify --refines proofs/versions/bounded.ts proofs/versions/increment.ts --replay target/RefinementCertificate.lean
target/debug/ts-verify --refines proofs/versions/precise.ts proofs/ambiguous.ts
target/debug/ts-verify --refines proofs/partialSpec.ts proofs/versions/relaxed.ts
target/debug/ts-verify --refines proofs/versions/strictBounds.ts proofs/ambiguousLimits.ts
```

`--refines 変更前.ts 変更後.ts` は、両ファイルの全関数をそれぞれの仕様で検証します。その上で、変更前の全関数について、同じ名前と型の関数が変更後にもあることを確認します。型述語は入力範囲と判定結果の一致が必要です。補助関数の追加は可能です。公開・非公開の区別は比較しません。

[Refinement.lean](Refinement.lean) の `Source.Refines 変更後 変更前` は、任意の入力と戻り値候補について、新しい仕様が正常に真を返すなら、元の仕様も正常に真を返すと保証します。両方の実装が返さない候補も対象です。変更前の仕様が一意であれば、変更後も元の関数の戻り値が変わらないことを `source_refined_results` から導けます。仕様を何度変更してもこの関係は推移します。

[bounded.ts](versions/bounded.ts) の `advance(x)` は `x` を返し、仕様は `x` 以上 `x + 2n` 以下の整数を許します。[increment.ts](versions/increment.ts) では新しい補助関数を使って `x + 1n` を返し、仕様もその値に限定しています。証明書の `source_trace_subset` と `source_reuses_proofs` では、[RefinedClient.lean](RefinedClient.lean) を使って呼び出し履歴や結果についての元の保証を引き継ぎます。[Advances.lean](examples/Advances.lean) は任意の回数だけ繰り返し、最終値の増分が呼び出し回数の2倍以内に収まることを、元の仕様だけで証明する例です。

[ClientIteration.lean](ClientIteration.lean) は、過去の返答によって反復回数や次の呼び出し先が変わる呼び出し側も扱います。仕様が許すどの応答でも不変条件を保ち、自然数の指標が減少すれば、停止することを証明できます。反復回数と関数を呼び出す回数には別々の上限を設定できます。

[Until.lean](examples/Until.lean) は目標値に達するまで `advance(x + 1n)` を呼びます。開始時の残りの距離を `d = max(目標値 − 開始値, 0)` とすると、元の仕様だけで呼び出し回数は `⌈d / 3⌉` から `d` 回、新仕様からは正確に `⌈d / 2⌉` 回と証明できます。上の `RefinementCertificate.lean` からこの例を検査できます。

```sh
(cd proofs && LEAN_PATH="$PWD/../target" lean -j1 --root=../target -o ../target/RefinementCertificate.olean ../target/RefinementCertificate.lean)
(cd proofs && LEAN_PATH="$PWD/../target" lean examples/Until.lean)
```

最後の3つの比較コマンドは終了コード 1 です。[precise.ts](versions/precise.ts) から [ambiguous.ts](ambiguous.ts) に変更すると、入力 `0n` に対する `nonnegative` の答えとして `1n` も許されます。[relaxed.ts](versions/relaxed.ts) の `unit` は、元の仕様がゼロ除算する候補 `0n` を許します。[RefinementProof.lean](RefinementProof.lean) は旧仕様の拒否理由を検査します。`lost_client_property` は呼び出し側がその候補を仕様から排除できなくなったことを示します。どちらの例も `--equivalent` では実装同士の結果が一致します。

[strictBounds.ts](versions/strictBounds.ts) と [ambiguousLimits.ts](ambiguousLimits.ts) の比較では、文字列長 `2^53 − 1`、配列長 `2^32 − 1` の境界で3件の差を検出します。Lean は長さを証明した値を使うため、この大きさの配列や文字列をメモリに展開する必要はありません。残る `onlyEmpty` については全入力で仕様の保存を証明します。

比較で差が見つかると、[ComparisonAudit.lean](ComparisonAudit.lean) により、元のファイルの全宣言について `before_finding` が証明済み・反証済み・未判定のいずれか1件の判定に対応することを保証します。`--equivalent` では変更後にも `after_finding` があります。未判定がない場合のみ、`comparison_decided` が全体の性質と個別判定の関係を示します。反例が1件でもあれば終了コードは 1 で、ほかの未判定は `comparison unknown` と表示します。反例がなく、全体の証明もできない場合は終了コード 2 です。

## 証明できる例

| 例 | 確認する性質 |
| --- | --- |
| [direct.ts](direct.ts) | `--require-source` による距離・範囲・上下限の補正・文字列結合・数値と型述語の検証 |
| [calls.ts](calls.ts) と [callFault.ts](callFault.ts) | 関数間の呼び出し、変数のスコープ、使われない引数を含む評価順序 |
| [literals.ts](literals.ts) | 仮数が偶数の値に丸める境界、非正規化数、極端な指数、負のゼロ |
| [radix.ts](radix.ts) | 2・8・10・16 進の整数リテラルと区切り文字 |
| [source.ts](source.ts) と [guards.ts](guards.ts) | 宣言一覧の照合、型述語の入力型・絞り込み先・判定式の照合 |
| [quoted.ts](quoted.ts) | エスケープと絵文字の復元、UTF-16 のコード単位での比較 |
| [textSearch.ts](textSearch.ts) と [textSearchFaults.ts](textSearchFaults.ts) | 文字列の検索開始位置、空文字列の一致、先頭から数えた添字 |
| [textBoundary.ts](textBoundary.ts) と [textBoundaryFaults.ts](textBoundaryFaults.ts) | `startsWith` の開始位置と `endsWith` の終端位置、省略時の動作 |
| [lastIndex.ts](lastIndex.ts) と [lastIndexFaults.ts](lastIndexFaults.ts) | 重なりを含む最後の一致、位置に `NaN` を指定した場合の動作 |
| [textUnit.ts](textUnit.ts) と [textUnitFaults.ts](textUnitFaults.ts) | `charAt` と `charCodeAt` による1コード単位の読み出しと範囲外の値 |
| [codePoint.ts](codePoint.ts) と [codePointFaults.ts](codePointFaults.ts) | `codePointAt` のサロゲートペア、下位サロゲートからの読み出し、対にならないサロゲート |
| [flow.ts](flow.ts) と [truth.ts](truth.ts) | 型の絞り込み、早期リターン、短絡評価、ゼロ除算の回避 |
| [presence.ts](presence.ts) | `x != null` が `0n` と空文字を残し、`null` と `undefined` を除くこと |
| [structural.ts](structural.ts) と [results.ts](results.ts) | レコードの変換、タグ付き共用体、戻り値のフィールド |
| [intersections.ts](intersections.ts) と [fieldFlow.ts](fieldFlow.ts) | レコードの交差型、プロパティの `typeof` による候補の絞り込み |
| [booleanProjection.ts](booleanProjection.ts) | `boolean` の値で変わるレコードの変換、直接変換と中間型を経た変換の一致 |
| [recursion.ts](recursion.ts) | 再帰が停止し、和が閉じた式と一致すること |
| [indexLoops.ts](indexLoops.ts) と [indexFault.ts](indexFault.ts) | 添字を進めるループ、複合代入、ループ本体でのゼロ除算と加減算の誤り |
| [conditionalLoops.ts](conditionalLoops.ts) | 条件付きの更新、`continue` でのゼロ除算の回避、最大値の由来 |
| [capturedLoops.ts](capturedLoops.ts) と [capturedLoopFaults.ts](capturedLoopFaults.ts) | 元の引数を使う集計、途中の状態が異なる2つの計算の一致、初期値の評価 |
| [whileLoops.ts](whileLoops.ts) と [whileExit.ts](whileExit.ts) | 末尾の増分、停止性、終了後の添字を使う平均値や判定 |
| [whileFaults.ts](whileFaults.ts) | 終了後の範囲外読み取り、破棄した値の計算や仕様の中のゼロ除算 |
| [positionLoops.ts](positionLoops.ts) と [positionLoopFaults.ts](positionLoopFaults.ts) | 添字による重み付け、内積、範囲外を読む反例 |
| [loopGuards.ts](loopGuards.ts) | 複数の早期リターンによる初期値の保護、添字と数値の比較 |
| [loopSteps.ts](loopSteps.ts) | 代入前の値の保存、除算の前の条件判定、複数の複合代入 |
| [loopStepFaults.ts](loopStepFaults.ts) | 上書きする値や未使用の変数の計算時の失敗、代入順の誤り |
| [earlyReturn.ts](earlyReturn.ts) と [versions/queries.ts](versions/queries.ts) | 最初の一致で戻るループと組み込みメソッドの同値性 |
| [guardedSearch.ts](guardedSearch.ts) と [earlyFaults.ts](earlyFaults.ts) | 最初の非ゼロ値で割る処理、判定と戻り値の計算時の失敗、添字のずれ |
| [positions.ts](positions.ts) と [positionFaults.ts](positionFaults.ts) | 配列どうしの対応する位置での加算、長さの確認漏れ、添字のずれ |
| [inlineReduce.ts](inlineReduce.ts) と [reduceFaults.ts](reduceFaults.ts) | 合計・最大値・全称判定、初期値や各ステップでの失敗 |
| [indexedReduce.ts](indexedReduce.ts) と [indexedReduceFaults.ts](indexedReduceFaults.ts) | 添字を使った重み付き合計、一致件数、全称判定、内積と2番目のステップの失敗 |
| [aggregates.ts](aggregates.ts) と [versions/fused.ts](versions/fused.ts) | 配列の変換と集計を1回の走査にまとめたときの同値性 |
| [invariants.ts](invariants.ts) と [reduce.ts](reduce.ts) | 空配列を含む全ての長さでループ不変条件が保たれること |
| [find.ts](find.ts) と [concat.ts](concat.ts) | 検索、配列の構築、長さと要素の関係 |
| [arrayMembership.ts](arrayMembership.ts) と [arrayMembershipFaults.ts](arrayMembershipFaults.ts) | 配列の検索開始位置、`NaN` と符号付きゼロ、元の配列上の一致位置 |
| [signed.ts](signed.ts) と [conversion.ts](conversion.ts) | 符号付きゼロ、丸め、整数変換の正確性 |
| [discriminated.ts](discriminated.ts) と [discriminatedFault.ts](discriminatedFault.ts) | 同じフィールドの型が候補ごとに違う場合の `if` と `switch`、分岐ごとの反例 |
| [variants.ts](variants.ts) と [flags.ts](flags.ts) | 複数のタグを組み合わせた絞り込み、変換後の値を使う関数呼び出し |
| [localWrites.ts](localWrites.ts) と [localWriteFaults.ts](localWriteFaults.ts) | 初期化した `let` への代入・複合代入と短絡評価。上書き前の計算が失敗する場合を含む |
| [localSteps.ts](localSteps.ts) と [localStepFaults.ts](localStepFaults.ts) | `bigint` と `number` の前置・後置の `++` と `--`。符号付きゼロが変わる反例を `Object.is` で区別する |
| [annotated.ts](annotated.ts) | 型注釈付きのローカル変数、ローカルなレコード型、配列と共用体の初期化 |
| [evaluation.ts](evaluation.ts) | `0n`、空配列、`NaN` が反例となる 5 種類の仕様違反。使われない初期化式のゼロ除算を含む |
| [textLimit.ts](textLimit.ts) と [partialLimits.ts](partialLimits.ts) | 文字列連結で上限を超える実装、実際の戻り値で失敗する仕様、別の候補でのみ失敗する仕様 |
| [broken.ts](broken.ts) と [overflow.ts](overflow.ts) | 反例と、配列長の上限を使った記号的な反証 |

本体と仕様のどちらにも、初期値を持つローカルな `const` と `let` を 1 文につき 1 つ宣言できます。`let` の型を保つ書き込みは、後でその値を読まない場合も順番に評価します。更新演算子は単独の文、初期化式全体、戻り値全体で使用できます。[stepValues.ts](stepValues.ts) と [stepValueFaults.ts](stepValueFaults.ts) では、後置なら更新前の数値、前置なら更新後の数値が得られることを検査します。

### 型注釈と実行時の値

[indexedTypes.ts](indexedTypes.ts) の `keyof` は、タグ付き共用体を含むレコードの全ての入力で読めるキーを列挙します。[RecordKeys.lean](RecordKeys.lean) がこの集合の一致を証明します。`T[K]` は 1 個以上の既知のキーについて、文字列リテラルの集合またはプリミティブ型の集合を求めます。配列の型を `number` で引いた場合は要素型になります。[indexedTypeFaults.ts](indexedTypeFaults.ts) では、キーに関する誤った条件と参照するフィールドの取り違えを反証します。

[inferElement.ts](inferElement.ts) は `T extends readonly (infer U)[] ? U : never` や `ReadonlyArray<infer U>` で配列の要素型を取り出します。[読み取り規則](ElementPattern.lean) は推論した変数を真の分岐だけで有効にします。偽の分岐には元の型やプリミティブ型を指定できます。結果が `never` になる引数は受け付けません。[inferElementFault.ts](inferElementFault.ts) では引数型と戻り値型を解決し、ゼロでの違反を検出します。

[callableTypes.ts](callableTypes.ts) は単一の関数型やコンストラクター型から `Parameters<F>[i]`、`ReturnType<F>`、`ConstructorParameters<C>[i]`、`InstanceType<C>` で型を取り出します。トップレベルの型エイリアスでは、型を明記した同一モジュールの関数を `typeof` で参照できます。[CallableTypes.lean](CallableTypes.lean) で呼び出しと構築の区別、引数型の出所と添字の範囲を証明します。対象はプリミティブ型か名前の付いた型を使う必須引数です。オーバーロード、ジェネリックなシグネチャ、明示的な `this` は対象外です。この型注釈は出力時に消え、コンストラクターは実行しません。[callableTypeFault.ts](callableTypeFault.ts) は第 2 引数の型を取り出し、`0n` での違反を検出します。

[tupleTypes.ts](tupleTypes.ts) はプリミティブ型からなる名前付き・名前なしタプルを型エイリアスで宣言し、添字で型を取り出します。[TupleIndex.lean](TupleIndex.lean) が固定位置、末尾の残余要素と `T[number]` の意味を証明します。[tupleTypeFault.ts](tupleTypeFault.ts) では省略可能な要素に含まれる `undefined` が反例になります。これは型注釈の処理です。実行時に配列の添字が範囲内かどうかは別途検証します。

[templateKeys.ts](templateKeys.ts) はテンプレートリテラル型で複数の文字列集合を組み合わせます。[TemplateKeys.lean](TemplateKeys.lean) は各位置で値を独立に選んだ連結結果の集合が、重複を取り除いた候補集合と一致することを証明します。重複除去前に 128 通りを超える場合は受け付けません。[templateKeyFault.ts](templateKeyFault.ts) では `"moveY"` が反例になります。

[mappedTypes.ts](mappedTypes.ts) では有限個のキーを指定する Mapped Types を扱います。[読み取り規則](MappedKeys.lean) は全フィールドに同じ型を指定する場合と、`[P in keyof T]: T[P]` で各フィールドの型を保つ場合に対応します。単一のレコードに対する `Record`、`Pick`、`Omit`、`Readonly`、`Required` も扱います。キーの変更や省略可能なフィールドは対象外です。[フィールドを取り違えた例](mappedTypeFault.ts) は反例が得られます。

[recordIndex.ts](recordIndex.ts) は安定したデータプロパティを文字列リテラルまたは計算したキーで読み取ります。[ScalarRecords.lean](ScalarRecords.lean) は評価順と、全ての有効な入力と共通キーで読み出しが成功して許された型の値が得られることを証明します。フィールドがなければ射影に失敗します。getter や Proxy による副作用は[実行規則](Operations.ja.md)で扱います。[recordIndexFault.ts](recordIndexFault.ts) は選んだ座標軸を無視した仕様を反証します。

[genericData.ts](genericData.ts) では型エイリアスや `interface` に `bigint`、`boolean`、`string`、`number` を渡します。`Pair<bigint, boolean>`、`ReadonlyArray<bigint>`、`T | undefined`、`readonly T[]` のようなデータ型が対象です。[型引数の読み取り](TypeApplication.lean)では各宣言内でだけ置換し、`{ T: T }` のキーを保ちます。制約や既定値、入れ子の型適用、ジェネリック関数は対象外です。[キーと値を取り違えた例](genericDataFault.ts) は具体的なオブジェクトで反証します。

[interfaces.ts](interfaces.ts) では、必須のデータプロパティを持つ `interface` を使います。複数の親は先に宣言し、同じキーの制約を交差型として結合します。対象は安定したデータの読み取りです。宣言のマージ、ジェネリックな親、メソッドや任意プロパティを持つインターフェイスは対象外です。

[assertions.ts](assertions.ts) では、単純な型に対する `as`、`satisfies`、前置の型アサーションと後置の `!` を消去し、元の値を使います。[assertionFaults.ts](assertionFaults.ts) の `cast` は引数が `undefined` のとき、戻り値の宣言が `string` でも `undefined` を返します。`--require-ecma` はこの場合、[出力の実行](EcmaProjection.lean) から、戻り値が宣言型に入らないことを独立に検証します。

[sequence.ts](sequence.ts) のカンマ演算子、`void`、式文は、使われない値も左から順に評価します。途中の失敗が後続の式に隠れないことを [sequenceFaults.ts](sequenceFaults.ts) で検査します。単項 `+` の仕様検証は `number` の式を扱います。空文と、デバッガーのない環境の `debugger;` はそのまま次の文に進みます。

### ビット演算と BigInt のべき乗

[bitwise.ts](bitwise.ts) は符号付きの BigInt のビット演算、左右のシフト、べき乗を扱います。[bitwiseNumber.ts](bitwiseNumber.ts) では 32 ビットへの変換とシフト量、`>>>` も検査します。[compoundBits.ts](compoundBits.ts) はループでの複合代入の例です。[BigPower.lean](BigPower.lean) はオペランドの評価順、`0n ** 0n`、負の指数と引数の計算失敗を区別します。[ECMA-262 の数値演算](https://tc39.es/ecma262/2025/multipage/ecmascript-data-types-and-values.html#sec-ecmascript-language-types-bigint-type) と [べき乗](https://tc39.es/ecma262/2025/multipage/ecmascript-language-expressions.html#sec-exp-operator) を参照しています。

[Search.lean](Search.lean) の候補探索では、大きすぎるシフト量・被演算数・べき乗の推定ビット長に 65,536 のしきい値を設けています。最終証明は元の演算の全入力に対する性質、または具体的な入力の失敗を検査します。探索で候補が出ず証明も成立しなければ未判定です。

## 保証の範囲

全ての判定で、Lean は元のソースからトップレベルの宣言、引数の順と名前、文字列・`bigint`・`number` リテラルの出現順と値、関数間の呼び出しを読み直します。各宣言が必ず1組の仕様検証に属すること、呼び出しが停止することも証明します。実装が値を返し、その値を渡した仕様が正常に評価されて真になることが、各入力に対する成功条件です。仕様に書かれていない要件の正しさは導けません。

全件を直接検証できた場合、証明書には次の定理が含まれます。反例の場合は `source_refuted : ¬ Source.ProgramCorrect sourceText` が入ります。

```lean
theorem source_correct : Source.ProgramCorrect sourceText
theorem source_typed : Source.TypedProgram sourceText
```

[SourceProgram.lean](SourceProgram.lean) ではこの命題の引数を元のファイルの文字列だけにしています。Lean 自身が実装と仕様の対応、引数と戻り値の型、検証する入力全体を決めます。例えば `bigint` は任意の整数、`number` は `NaN`、無限大、両方のゼロを含む全ての有効な値です。型述語のほかに、プリミティブ型とその共用体、文字列リテラルの共用体、レコードとタグ付き共用体、読み取り専用の密な配列を扱えます。[SourceResults.lean](SourceResults.lean) では、各引数の型に対して入力が実在し、どの入力でも実装の戻り値が一意に決まり、その値が仕様を満たすことを示しています。

[SourceTyping.lean](SourceTyping.lean) の定理を使って生成する `source_typed_results` では、各関数が返す値が宣言型に収まり、元の引数と組み合わせて事後条件の入力として使えることも確認します。例えば、`number` の結果には対応する binary64 の表現があり、配列は長さと要素の制約を満たします。仕様が常に `true` を返す場合も、この検証を行います。[ValueClosure.lean](ValueClosure.lean) ではフィールドの取り出しや配列の変換が保つ性質を証明しています。

[NativeDomain.lean](NativeDomain.lean) に基づく `source_native` は、引数と結果に含まれる全ての数値に binary64 表現があり、配列や文字列の長さを `Number` と `BigInt` で往復変換しても値が変わらないことを保証します。レコードの配列の各フィールドも対象です。[NativeClient.lean](NativeClient.lean) に基づく `source_native_clients` は、途中の結果を見て呼び出し先を選ぶ処理について、仕様が許すすべての経路でこの性質が保たれることを示します。

[Pipeline.lean](Pipeline.lean) の定理から `source_composition` も生成します。同じファイルで検証した関数の戻り値を次の関数の任意の引数位置に渡せます。残りの引数は型を満たす任意の値です。型がつながる有限列なら、実装だけを順に呼び出した結果が各段階の仕様を満たし、最後の戻り値も宣言型に収まることを保証します。入出力が同じ型の列は任意の有限回だけ繰り返せます。

`--require-unique` では [ExactPipeline.lean](ExactPipeline.lean) に基づく `source_post_iff` と `source_trace` が加わります。各段階の仕様だけを満たす値の列は、途中も最後も実装の計算結果と一致します。[Iterations.lean](examples/Iterations.lean) は [unique.ts](unique.ts) の証明書を読み込み、任意の整数 `x` に `next` を任意の自然数 `n` 回適用したとき、途中の値が `x + 1, …, x + n` に限られ、最後の値が `x + n` になることを確認する例です。`n = 0` では、途中の値の列は空で結果は `x` です。

[ScalarInterpret.lean](ScalarInterpret.lean) は関数宣言とアロー関数、局所変数、分岐、早期リターン、型ガード、短絡評価、同一ファイル内の関数呼び出し、組み込み関数などを解釈します。ループでは開始時と 1 要素を追加したときに仕様が保たれることを証明し、再帰では引数が減ることを確認します。[ScalarIteration.lean](ScalarIteration.lean) と [ScalarRecursion.lean](ScalarRecursion.lean) では、入力の大きさに依存する探索上限を置いていません。

[inline.ts](inline.ts) は `map` と `filter` のアロー関数で外側の引数を使う例です。各要素を処理してから、次の配列メソッドを呼び出します。[EagerQueries.lean](EagerQueries.lean) は、変換が全要素で成功する場合に限った証明として、後続の `some` や `every` と走査をまとめても結果と失敗原因が保たれることを示します。[inlineFaults.ts](inlineFaults.ts) の `eagerMap([1n, 0n])` では、`some` が呼ばれる前に2番目の要素でゼロ除算が発生します。

`map`、`filter`、`some`、`every`、`find`、`findIndex` のアロー関数では、2番目の引数に0から始まる添字を受け取れます。[IndexNumber.lean](IndexNumber.lean) は、どの配列長でも数値としての `i`、`xs[i]` の添字、`BigInt(i)` が同じ整数を表すことを証明します。[positions.ts](positions.ts) では2つの配列の長さが等しいときに限って対応する要素を読み取ります。[indexedSelection.ts](indexedSelection.ts) では絞り込む前の配列での位置を使います。

`xs.reduce((acc, x) => acc + x, initial)` のように、初期値を明示して左から順に集計できます。アロー関数は外側の引数も参照できます。[reduceFaults.ts](reduceFaults.ts) の `receiver([0n])` は、初期値の `xs[1]` を評価する前に `map` でゼロ除算になります。空配列では初期値の評価で失敗します。[FoldTransform.lean](FoldTransform.lean) は、先行する `map` や `filter` が全要素で正常に評価できる場合、後続の集計と走査をまとめても結果と最初の失敗原因が保たれることを証明します。

```sh
target/debug/ts-verify --equivalent proofs/aggregates.ts proofs/versions/fused.ts
```

`reduce` のアロー関数は3番目の引数に添字を受け取れます。[IndexedReduction.lean](IndexedReduction.lean) は分割した後半で前半の長さから添字を再開すると、通しで集計した場合と結果も失敗原因も一致することを示します。[FoldObservation.lean](FoldObservation.lean) を使い、内積では長さが等しい場合に限って相手の配列を同じ位置で読めることを証明します。長さが違う場合は、この例では `0n` を返します。

添字ループでは `for (let i = 0; i < xs.length; i++)` と等価な `++i`、`i += 1`、`i = i + 1` を扱えます。`xs[i]` はその時点の要素を指します。集計ループでは添字を `number` として使うことも、`BigInt(i)` や `ys[i]` に使うこともできます。別の配列を読む場合は、範囲内であることの証明が必要です。更新は1つの累積変数への代入で、`+=` のような複合代入や `if` と `continue` によるスキップも許します。[IndexLoop.lean](IndexLoop.lean) は実際の binary64 の加算、比較、添字読み出しを行う手順が、要素を先頭から順に処理する手順と、失敗時も含めて一致することを証明します。生成される `indexed0` などの定理がこの結果を各関数のソースに結び付けます。[GuardedLoop.lean](GuardedLoop.lean) では、要素だけに依存して必ず正常終了する条件なら、先に絞り込みを行っても同じ結果になることを示しています。

[WhileLoop.lean](WhileLoop.lean) は `let i = 0; while (i < xs.length) { …; i++; }` の形を扱います。累積変数と添字はループ直前の2つの `let` でどちらから宣言しても構いません。正常終了時には、長さ `n` の配列で条件を `n + 1` 回調べ、添字は正確に `n` になります。最後の増分を飛ばし得る `continue` や任意の `while` は対象外です。

[CapturedLoop.lean](CapturedLoop.lean) は、初期値・更新式・最後の戻り値の式から関数の引数を参照できるループを扱います。途中で分割しても、参照する引数は最初と同じ値です。初期化前の `if` で戻ると、初期値も評価しません。[capturedLoops.ts](capturedLoops.ts) の `portions` では、予算から毎回引く計算と最後に合計を引く計算を、各段階で「残額 ＝ 予算 − 累計」が成立することから証明します。

```sh
target/debug/ts-verify --require-unique --require-total-spec proofs/capturedLoops.ts
target/debug/ts-verify --equivalent proofs/positionLoops.ts proofs/indexedReduce.ts
target/debug/ts-verify --equivalent proofs/whileLoops.ts proofs/positionLoops.ts
```

ループ内で局所的な `const` に値を保存し、同じ累積変数を複数回更新できます。`if` と `continue` で後続の処理を飛ばせます。最後の条件分岐では各分岐で1回ずつ代入できます。[LoopSequence.lean](LoopSequence.lean) では、途中の計算の失敗が後の代入で消えないことや、`false` からの `||=` と `true` からの `&&=` が、条件判定で失敗する場合を含めてそれぞれ `some` と `every` に一致することを証明しています。

検索ループでは `for (const x of xs) { if (条件) return 値; } return 既定値;` の形を扱えます。添字ループでも同じ構文を使え、一致時の戻り値に限り添字そのものを使えます。[EarlyReturn.lean](EarlyReturn.lean) と [FirstLoop.lean](FirstLoop.lean) は、最初の一致または失敗で終了し、全ての条件判定が偽のときだけ既定値を評価することを証明します。[SearchResult.lean](SearchResult.lean) は、これを `find`、`findIndex`、`some`、`every` の結果と結び付けます。

[RecordUnion.lean](RecordUnion.lean) と [RecordSchema.lean](RecordSchema.lean) では、レコード型の包含判定と「変換元の全ての値が変換先のいずれかの型に入ること」が同値だと証明しています。`boolean` のプロパティを `true` 用と `false` 用の2通りに分けることもできます。[RecordProjection.lean](RecordProjection.lean) が変換後のキーと値の保存を確認します。候補の型が互いに排他的なら、同じ型への変換で値が変わらず、中間の型を経由しても直接変換と結果が一致します。証明書では、実際に使う各変換についてもこれらの性質を確認します。

[Discriminant.lean](Discriminant.lean) では、各候補のリテラルから条件の真偽を判定できる場合、分岐後に残る型の候補と実際にその分岐に進む値が正確に対応することを示しています。短絡評価でスキップされるフィールドはその候補に存在しなくても構いません。[RecordFields.lean](RecordFields.lean) では、フィールドから読み取れる値の種類と、全ての入力でそのフィールドを読める条件を別々に証明しています。[RecordFlow.lean](RecordFlow.lean) は、条件を判定できなければ型の候補を残します。

[RecordObservation.lean](RecordObservation.lean) は、`typeof t.value` やリテラル判定と値次第で結果が変わる条件を組み合わせても、実際に到達する候補が残ることを証明します。各組に共通するキーの値や型が両立しなければ、組ごとに異なるフィールドで区別できます。[RecordMeet.lean](RecordMeet.lean) と [RecordIntersection.lean](RecordIntersection.lean) は、`A & (B | C)` のような交差型の計算結果が両方の条件を満たす値と正確に対応することを証明します。両立しない候補は除き、全ての候補が消えるレコード型は入力型として受け付けません。

[RecordCoercion.lean](RecordCoercion.lean) と [RecordCoverage.lean](RecordCoverage.lean) は分岐内の変換を扱います。条件から候補を正確に判定できる場合、変換の可否と、その分岐に進む全ての有効な入力で型とフィールドが保たれることが同値です。成立しない場合には、その分岐に到達して変換に失敗する入力が存在します。これはモデル上の包含関係についての証明です。TypeScript の型検査が受け付けることも別途必要です。

[ECMAScript 6.1.4](https://tc39.es/ecma262/multipage/ecmascript-data-types-and-values.html#sec-ecmascript-language-types-string-type) に従い、文字列の長さは UTF-16 のコード単位で 0 から 9,007,199,254,740,991 までです。共用体、レコードの値、配列要素にも同じ条件を課します。[NativeText.lean](NativeText.lean) はこの範囲の長さを正確に数値化できることを証明します。連結で上限を超えると、結果が未使用でもモデル上の失敗です。[TextCapacity.lean](TextCapacity.lean) では、最大長の文字列の存在と長さを証明して反例に使い、巨大な文字列の生成を避けます。実行環境ごとのメモリの上限や例外の種類は扱いません。

レコードのフィールド型に使う文字列リテラルに限り、構造的な型の包含を判定する証明でより長い値を1つ使えるように、長さを 9,007,199,254,740,990 以下に制限しています。

文字列検索では、検索する文字列と省略可能な位置を指定します。位置は先頭から UTF-16 のコード単位で数えます。小数部はゼロ方向に切り捨て、位置を 0 から文字列長の範囲に収めます。空文字列は末尾でも一致します。`indexOf` と `lastIndexOf` は一致がなければ `-1` を返します。

| メソッド | 位置の意味 | 省略時と `undefined` | `NaN` |
| --- | --- | --- | --- |
| [`indexOf`](https://tc39.es/ecma262/2025/multipage/text-processing.html#sec-string.prototype.indexof) と [`includes`](https://tc39.es/ecma262/2025/multipage/text-processing.html#sec-string.prototype.includes) | 一致開始位置の下限 | 0 | 0 |
| [`startsWith`](https://tc39.es/ecma262/2025/multipage/text-processing.html#sec-string.prototype.startswith) | 一致を検査する開始位置 | 0 | 0 |
| [`endsWith`](https://tc39.es/ecma262/2025/multipage/text-processing.html#sec-string.prototype.endswith) | 一致の直後の位置 | 文字列長 | 0 |
| [`lastIndexOf`](https://tc39.es/ecma262/2025/multipage/text-processing.html#sec-string.prototype.lastindexof) | 一致開始位置の上限 | 文字列長 | 文字列長 |

[TextSearch.lean](TextSearch.lean)、[TextBoundary.lean](TextBoundary.lean)、[LastIndex.lean](LastIndex.lean) でこれらの規則を証明します。たとえば `"aaaa".lastIndexOf("aa", 1.5)` の結果は `1` です。位置 0 の一致と重なり、指定位置より先まで続く一致も対象です。

文字列の `s[i]` で範囲外を読むとモデル上の失敗になります。次の3メソッドは範囲外でも値を返します。検証器ではいずれも `number` 型の引数を1つ指定します。小数部はゼロ方向に切り捨て、`NaN` は位置 0、負の整数と正負の無限大は範囲外として扱います。

| メソッド | `"😀"` の位置 0 | 位置 1 | 範囲外 |
| --- | --- | --- | --- |
| [`charAt`](https://tc39.es/ecma262/2025/multipage/text-processing.html#sec-string.prototype.charat) | `"\uD83D"` | `"\uDE00"` | `""` |
| [`charCodeAt`](https://tc39.es/ecma262/2025/multipage/text-processing.html#sec-string.prototype.charcodeat) | `55357` | `56832` | `NaN` |
| [`codePointAt`](https://tc39.es/ecma262/2025/multipage/text-processing.html#sec-string.prototype.codepointat) | `128512` | `56832` | `undefined` |

[TextUnit.lean](TextUnit.lean) は1コード単位の読み出しを扱います。[CodePoint.lean](CodePoint.lean) は、指定位置が上位サロゲートでその直後が下位サロゲートのときだけ `codePointAt` が2単位を結合することを証明します。下位サロゲートや対にならないサロゲートの位置では、そのコード単位の数値を返します。

配列は長さが 0 から 4,294,967,295 の範囲にある全ての密な配列を対象とします。添字 `xs[i]` で配列の範囲外を読むと、モデルでは検証上の失敗として扱います。欠損も仕様の一部にする場合は `xs.at(i)` と `undefined` を使えます。

[ArrayMembership.lean](ArrayMembership.lean) はプリミティブ値の配列の検索を扱います。[`includes`](https://tc39.es/ecma262/2025/multipage/indexed-collections.html#sec-array.prototype.includes) は SameValueZero で比較するため `NaN` にも一致します。[`indexOf`](https://tc39.es/ecma262/2025/multipage/indexed-collections.html#sec-array.prototype.indexof) は厳密等価比較を使うため `NaN` には一致しません。どちらも `0` と `-0` を同じ値として扱います。開始位置の省略、`undefined`、`NaN` は先頭からの検索です。小数部をゼロ方向に切り捨てた後の負の整数は、末尾から数え、先頭より前なら 0 とします。開始位置が配列長以上なら一致はありません。結果の添字は元の配列の先頭から数えるため、`["a", "b"].indexOf("b", -1)` は `1` です。レコードの同一性に基づく検索は対象外です。

`--allow-translation` で一部の関数を変換した式で検証した場合、ファイル全体の定理は `FileCorrect` またはその否定です。直接解釈に対応していない実装と仕様については、Rust が変換した式とソースの対応を信頼します。どちらのモードでも、TypeScript の構文・型検査、モデルと JavaScript の意味の一致、通常の組み込み関数、入力の型と実行環境の前提は検証の外にあります。外部の依存先、任意の副作用、ゲッターやプロキシ、穴のある配列、実行資源の枯渇、JavaScript エンジンやコード生成器自体の正しさは対象外です。未対応の文や関数があればファイル全体を未判定とします。

検証器の回帰テストには `RUST_TEST_THREADS=1 cargo test --locked -p tsc-rs-verify -- --include-ignored` を使います。`target/debug/ts-verify --check` では、さらに [参照用のコンパイラ](../docs/setup.md) とこのリポジトリの型検査結果を照合します。レコードの代入と交差型にはそれぞれ 88 × 88 通りを使います。この照合は有限のテストです。通常の検証に成功する全サンプルについて一意性と全域性も調べ、それぞれの反例の件数を照合します。未判定が残るとテストは失敗します。

対応する構文、各モデルの定理、コンパイラとの照合方法は [英語の詳細リファレンス](README.md) にまとめています。
