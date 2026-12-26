# 出力 JavaScript の動作を Lean で証明する

[基本の使い方](README.ja.md) · [ハーネスと KPI](harness/README.ja.md) · [English](Operations.md)

検証条件はモードごとに違います。関数に書いた仕様を証明するモードと、引数や呼び出し履歴について決まった性質を証明するモードがあります。後者で `ProgramCorrect` が成立しても、その関数が業務上必要な条件を満たすかは別に確認が必要です。

検証は Rust と Lean 4 で行います。通常の検証で入力プログラムを実行することはありません。Lean はソースとコンパイラーの ESNext 出力をそれぞれ読みます。対象の構文を解釈できないとき、余分な宣言があるとき、証明を構築できないときは検証成功になりません。JavaScript エンジン、Rust コンパイラー全体、Lean で定義した規則と ECMA-262 全体との一致は保証の範囲外です。

[`--generic`](Types.ja.md) は純粋なジェネリック関数の戻り値と型消去後の JS を検査します。型だけを先に検査する `--type-level` では JS の動作は保証されません。

## 試す

リポジトリ直下で実行します。証明書と JS の出力先には新しいパスを指定してください。

```sh
cargo build --release --locked -j 2 -p tsc-rs-cli -p tsc-rs-verify
export RUST_TEST_THREADS=1 LEAN_NUM_THREADS=1
v=target/release/ts-verify
"$v" --batch --jobs 1 --json proofs/valid.ts proofs/control/for.ts proofs/state/counter.ts
"$v" --batch --project --require-ecma --require-unique --require-total-spec proofs/project/main.ts
"$v" --require-ecma proofs/direct.ts
"$v" --project --require-ecma --require-unique --require-total-spec proofs/project/main.ts --emit target/RuntimeCertificate.lean
"$v" --stateful proofs/state/update.ts --emit target/StatefulCertificate.lean
"$v" --heap proofs/objects/transfer.ts --emit target/HeapCertificate.lean
"$v" --async --emit-js target/recover.mjs proofs/async/recover.ts --emit target/Recover.lean
"$v" --async --match-js target/recover.mjs proofs/async/recover.ts --replay target/Recover.lean
"$v" --promise proofs/async/finally.ts
"$v" --destructure proofs/objects/destructuring.ts
"$v" --loop proofs/control/for.ts
"$v" --loop proofs/control/catchFinally.ts
"$v" --for-await proofs/async/forAwait.ts
```

`--emit` は証明書にソース全体を含めます。`--replay` は現在の入力から検証をやり直し、証明書をバイト単位で照合します。指定された証明書を実行しません。`--emit-js` で保存するのは検証成功時だけです。反例が証明された場合は `--emit` でその証明書を保存できます。終了コードは成功が 0、反例が 1、未判定・入力エラー・照合不一致が 2 です。

## 自分のファイルをまとめて検証する

`--batch` は各入力の全実装に明示仕様があることを要求し、TS と新しく生成した JS を検査します。ファイル名は自由です。指定したファイルを独立した検証単位として扱います。`--project` では各入口から到達可能なローカルモジュールが検証単位です。全入口で共有する関数は入口ごとに検証します。

通常の純粋な関数、可変状態、ヒープ、ループ、配列の反復、分割代入、非同期関数と Promise チェーンから適用可能な規則を選びます。固定の動作だけを証明するモードは自動選択しません。`--require-ecma`、`--require-unique`、`--require-total-spec` を指定した場合は、その条件を課せる純粋関数またはプロジェクトが対象です。検証条件を緩めて再試行することはありません。

`--jobs N` の範囲は 1 から 64、既定は 1 です。呼び出しごとに共通の Lean モジュールを空の作業ディレクトリに構築し、ワーカーごとに入力と出力を分けます。`--json` の `results` は引数の順です。正常終了は 0、反例があれば 1、入力エラーまたは未判定が 1 件でもあれば 2 です。証明書や JS を保存するときは個別のコマンドを使います。[一括検証の集計方法](harness/README.ja.md) も参照してください。

## 外部状態からの独立性

`--pure` では `--require-ecma` の全検査に加え、[純粋性の検査](EcmaPurity.lean) を出力 JS に適用します。単一ファイル、`--project`、`--batch` で使えます。`--pure` を指定した場合、専用の別の検証モードへの切り替えは行いません。

- `runtime_no_access` は、到達した全状態で外部の名前解決、プロパティ参照、外部呼び出しが発生しないことを示します。引数、ローカル変数、静的に解決できる直接呼び出し、プリミティブ演算、条件分岐を許します。ローカルな `let` への再代入は関数内に閉じます。
- `runtime_unchanged` は、外部処理に任意の結果や状態変更を許しても、任意の初期状態と実行ステップ数に対して、計算結果が閉じた実行と一致し、外部状態は保存され、アクセス履歴は空になることを示します。例外やステップ上限での中断でも成立します。
- 仕様を満たす場合は `runtime_pure_results` が [各関数の戻り値と型述語](EcmaPureContract.lean) を保証します。仕様のある関数とその `_ensures` を別々に呼び出し、双方が外部にアクセスせず正常に戻ることを、TS の入力型に属する全引数について示します。

外部状態からの独立性は、厳格な ES モジュールの任意のプリミティブ引数について成立し、[引数が減る再帰](EcmaPureRecursion.lean) も含みます。`Math.abs`、`Object.is`、文字列の `.length` など、プロパティ参照や差し替え可能な組み込みを含む宣言が 1 件でもあれば未判定です。実行エンジンの資源制限や外部コードの呼び出し元はモデルの範囲外です。

`--pure-text` は再帰のないプログラムを TS の宣言型の範囲で検証します。実装と仕様の双方で、到達する全ての `.length` が[プリミティブな文字列](EcmaPureText.lean)を読むことを `text_receiver` で示します。[文字列自身の長さプロパティ](EcmaPureTextBox.lean) は UTF-16 のコード単位を数えます。対象の呼び出しでは、どのステップ上限でも `text_unchanged` が外部状態の保存と空のアクセス履歴を保証します。[型アサーションで数値が残る例](pureText/unsafeGuard.ts) や [getter の可能性がある例](pureText/unsupportedGetter.ts) は未判定です。`--harness --pure-text --jobs 1` では [fault.ts](pureText/fault.ts) の反例を含む例を検査できます。[長さの仕様](pureText/length.ts) は成立しますが、`--require-unique` を付けると、空文字列に対する `===` が `+0` と `-0` の両方を許すことが分かります。

`text_index` は実装と仕様で実際に評価した添字について、対象が文字列で、添字が 0 以上かつ長さ未満の整数であることを示します。この範囲では[文字列自身のプロパティ](EcmaPureTextIndexBox.lean)が 1 個の UTF-16 コード単位を返すため、[継承した getter](EcmaPureTextKey.lean) を呼びません。[先頭を読む例](pureText/first.ts) と [型を絞る例](pureText/guardedIndex.ts) はこの条件を満たします。[絵文字の仕様](quoted.ts)では、`r === "😀"` が成り立つときだけ `r[0]` と `r[1]` を読むので、どちらにも実際のコード単位があります。[仕様だけで無条件に添字を読む例](pureText/unguardedContract.ts) は、実装が入力をそのまま返していても未判定です。[無条件の読み取り](pureText/unguardedIndex.ts) や [`?.[0]`](pureText/optionalIndex.ts) では空文字列、[範囲だけを比較する例](pureText/weakIndex.ts) では `0.5` という添字で継承した getter を呼ぶ可能性があるため、未判定です。

## 独立した実行規則を通す

`--require-ecma` は通常の `--require-js` の検査に加え、出力 JS から [EcmaRead.lean](EcmaRead.lean) が引数や戻り値の型に依存しない実行プログラムを作ります。対象はプリミティブ値を扱う関数の直接呼び出しと一部の組み込みです。配列引数は対象外です。

- [EcmaRules.lean](EcmaRules.lean) は一段ごとの状態遷移を定義します。短絡、引数の順序、途中の例外を区別します。[EcmaEvaluate.lean](EcmaEvaluate.lean) と [EcmaEvalComplete.lean](EcmaEvalComplete.lean) は合成的な計算と遷移を結びます。
- `runtime_read` で出力の全文からの読み取り、`runtime_matches` で全実装、型述語、仕様と TS 側の対応を確認します。呼び出しに循環がない場合は、`runtime_bound` と `runtime_terminates` で一様な計算量の上限と停止を確認し、`runtime_unsupported` で対象外の評価を区別します。
- `runtime_typed` は型の定義域での実装と仕様の充足を、`runtime_results` は実際の戻り値についての契約を与えます。仕様が許す戻り値の一意性、候補全体での仕様の全域性は `--require-unique` と `--require-total-spec` で追加します。`runtime_clients` は公開関数を呼ぶ利用側の証明に使えます。
- [Runtime.lean](examples/Runtime.lean) はプロジェクトの `fee` が全入力で `1n` を返すことと、全入力に共通する最小の実行上限がモデルの 47 遷移であることを証明します。遷移数は実機での経過時間とは別の量です。

`--require-ecma` と `--pure` が扱う再帰は [recursion.ts](recursion.ts) の形です。`bigint` を 1 個受け取って `bigint` を返す関数が `n <= 0n` で終了し、`n - 1n` で自分を呼びます。[帰納法](EcmaRecursion.lean) により、評価器の深さが `max(n, 0) + 1` あれば十分だと示します。実行器のステップ上限は入力に依存し、`runtime_eventually` は各完了結果が十分なステップ数で安定することを証明します。[recursionFault.ts](runtime/recursionFault.ts) では `1n` を与えると、一方の関数で数え過ぎ、別の関数でゼロ除算が起きます。

文字列の [テンプレートと concat](textTemplate.ts) は文字列型の置換式と引数を受け取り、UTF-16 のコード単位を保存します。添字の範囲外、単独のサロゲート、[文字列の長さ上限を超える例](textTemplateFaults.ts) も区別します。上限を使う反例はソースと出力の対応を検査する通常モードで扱います。

[String.raw](rawTemplate.ts) は [テンプレートの生の文字列](https://tc39.es/ecma262/2025/multipage/ecmascript-language-lexical-grammar.html#sec-static-semantics-trv) と文字列の置換式を連結します。CRLF と CR は LF に変わり、エスケープ表記は保持されます。組み込みの `String` をタグ以外に使うファイルは拒否します。[評価規則](RawTemplateLaws.lean) は置換式の例外と連結後の長さを区別します。[違反例](rawTemplateFault.ts) で両者の出力の違いと上限超過を確認できます。

[文字列のオプショナルチェーン](textOptional.ts) は、`?.length`、`?.[index]`、`?.charAt?.(0)`、`?.at(index)?.length` などを扱います。連続するチェーンのレシーバーが `null` または `undefined` ならキーや引数を評価しません。[textOptionalFaults.ts](textOptionalFaults.ts) では、レシーバーが空文字列のときのゼロ除算も検査します。

## 明示仕様、例外、可変状態

ブロックでは [終了結果の記録](https://tc39.es/ecma262/2025/multipage/ecmascript-data-types-and-values.html#sec-completion-record-specification-type) と [try の評価規則](https://tc39.es/ecma262/2025/multipage/ecmascript-language-statements-and-declarations.html#sec-try-statement-runtime-semantics-evaluation) を使います。[Proxy の get](https://tc39.es/ecma262/2025/multipage/ordinary-and-exotic-objects-behaviours.html#sec-proxy-object-internal-methods-and-internal-slots-get-p-receiver)、[配列の安定ソート](https://tc39.es/ecma262/2025/multipage/indexed-collections.html#sec-array.prototype.tosorted)、[リソース解放](https://tc39.es/proposal-explicit-resource-management/#sec-disposeresources) にも専用の実行規則があります。各モードはその入力言語に沿って、ソースと出力モジュールの全文を読み取ります。複数の例の組み合わせには証明の追加が必要になる場合があります。

| モードと例 | 証明する条件と前提 |
| --- | --- |
| `--stateful` [update.ts](state/update.ts) | モジュール内の非公開 `let` 変数と関数の引数は `bigint` です。任意の呼び出し前の値を対象に、結果と書き込み後の状態を検証します。 |
| `--heap` [transfer.ts](objects/transfer.ts) | 2 個の引数が同じオブジェクトを参照する場合を含め、`balance` の加減算を検証します。書き込み可能な own データプロパティを仮定します。 |
| `--blocks` [finally.ts](blocks/finally.ts)、[throw.ts](blocks/throw.ts) | 任意個の `bigint` 引数の全入力で、ローカル変数の更新と入れ子の `try` の終了結果を検査します。`finally` が正常終了すると保留中の結果を引き継ぎ、`return` や `throw` があれば置き換えます。外へ投げる `bigint` には `f_throws` を書きます。 |
| `--object-graph` [graphSpec.ts](objects/graphSpec.ts)、[graphCopy.ts](objects/graphCopy.ts) | 入れ子のオブジェクトと密な配列を作成し、プロパティや添字を経由する参照、別名経由の書き込み、`Object.assign` の浅いコピーと同一性を検証します。[graphBindings.ts](objects/graphBindings.ts) の参照の再代入、[graphRest.ts](objects/graphRest.ts) と [graphArrayRest.ts](objects/graphArrayRest.ts) の残余要素、[graphMerge.ts](objects/graphMerge.ts) の複数スプレッドによる上書きも扱います。[graphLiteralPattern.ts](objects/graphLiteralPattern.ts) は取得済みの参照から新しい値を組み立て、入れ子のパターンで取り出します。[graphValue.ts](objects/graphValue.ts) と [graphFreshAssign.ts](objects/graphFreshAssign.ts) では新しいリテラルを使い、コピーを始める前にコピー先とコピー元が決まることも扱います。 [graphPattern.ts](objects/graphPattern.ts) は分割代入の評価順、[graphRange.ts](objects/graphRange.ts) は `copyWithin` の重なる領域、[graphArrayChain.ts](objects/graphArrayChain.ts) は `reverse`、`slice`、`with` と元の配列への影響を検証します。[graphJoinChain.ts](objects/graphJoinChain.ts)、[graphPatch.ts](objects/graphPatch.ts)、[graphMapFlat.ts](objects/graphMapFlat.ts) では `concat`、`flat`、`splice`、`toSpliced`、`map`、`flatMap` の結果に残る参照を確認します。[graphFilterEach.ts](objects/graphFilterEach.ts) は同じオブジェクトへの書き込みが 2 回発生する例です。[graphFold.ts](objects/graphFold.ts) は `map` した値を `reduce` で集計します。 |
| `--local` [localLiteral.ts](objects/localLiteral.ts)、[localProxy.ts](objects/localProxy.ts) | すべての許容初期ヒープで、関数内のオブジェクト生成、プロパティ操作とその副作用、`bigint` の結果を検査します。 |
| `--constructor` [constructorSpec.ts](objects/constructorSpec.ts)、[constructorEarly.ts](objects/constructorEarly.ts) | 基底と派生の private フィールドの初期化、`super`、引数プロパティ、構築中のオーバーライド呼び出しを追います。private の読み取りが例外を起こしたときの途中の状態にも仕様を書けます。 |
| `--factory` [factoryLocal.ts](objects/factoryLocal.ts)、[factoryShared.ts](objects/factoryShared.ts) | 任意の有限呼び出し列で、返したオブジェクトと以前の返り値を比較します。関数内で毎回クラスを作る場合とモジュールのクラスを共有する場合について、`instanceof` と `#value in other` の両方向の結果を検査します。 |
| `--receiver` [receiverSpec.ts](objects/receiverSpec.ts)、[receiverHidden.ts](objects/receiverHidden.ts) | `Reflect.get` の receiver に応じて private フィールドを使う getter が成功するかを検査します。失敗を捕捉した後の値、対象の状態、`instanceof` と private フィールドの有無を区別します。 |
| `--setter` [setterSpec.ts](objects/setterSpec.ts)、[setterFalse.ts](objects/setterFalse.ts) | `Reflect.set` と strict 代入について、Proxy の `set` が `false` を返した後も残る更新、例外、戻り値、setter の呼び出し回数を比較します。 |
| `--visibility` [visibilitySpec.ts](objects/visibilitySpec.ts)、[visibilityFixed.ts](objects/visibilityFixed.ts) | `preventExtensions`、`in`、削除を順に行い、例外を捕捉するたび、次の操作に直前の状態を渡します。own プロパティと継承した値を区別します。 |
| `--object-script` [scriptSpec.ts](objects/scriptSpec.ts)、[scriptPartial.ts](objects/scriptPartial.ts) | `value` を持つデータオブジェクトとそれを参照するアクセサーを組み合わせ、読み書き、複数ソースの `Object.assign`、入れ子の `try` を追います。`_ensures` は結果、例外、理由、指定した各変数の最終値を受け取ります。 |
| `--decorators` [basic.ts](decorators/basic.ts)、[stacked.ts](decorators/stacked.ts) | 標準形式のクラス・メソッド・自動アクセサーのデコレーターと `addInitializer` の実行順を検査します。[変換後の処理系比較](differential/decorators.md) は別に測定します。 |
| `--computed` [computedSpec.ts](objects/computedSpec.ts) | 同じ説明の異なる `Symbol` 2 個、数値キー、文字列キーを使う `Object.assign` について、setter の順番、状態の更新とプロパティ記述子を検査します。 |
| `--construct` [boundConstruct.ts](closures/boundConstruct.ts)、[arrowConstruct.ts](closures/arrowConstruct.ts) | 通常の関数、束縛された関数、アロー関数に対する `Reflect.construct` の終了結果と `newTarget` の扱いを検査します。 |
| `--array-sparse` [sparseDelete.ts](arrays/sparseDelete.ts)、[sparseBoundary.ts](arrays/sparseBoundary.ts) | コピーした配列の書き込み、削除、長さの変更を扱います。すべての入力と `4294967295` を含む数値キーで、穴、所有プロパティ、読み取った値を検査します。 |
| `--array-foreach` [forEachFill.ts](arrays/forEachFill.ts)、[forEachSnapshot.ts](arrays/forEachSnapshot.ts) | `forEach` が最初の長さを保持し、訪問時に要素の有無を調べる動作を追います。コールバックで後続要素を削除したり穴を埋めたりする例があります。 |
| `--array-sort` [sortAscending.ts](arrays/sortAscending.ts)、[sortSquared.ts](arrays/sortSquared.ts) | 密な `bigint` 配列の `toSorted` とコピー上の `sort` を扱います。すべての合法な長さで、同順位の要素を含む順番、各値の個数、長さを証明します。 |
| `--array-stack` [stackUpdate.ts](arrays/stackUpdate.ts) | コピー上の `pop` と `push` に対し、空の配列での既定値、末尾の値、それ以外の要素が保持されることを証明します。 多項式の範囲では[判定器](EcmaArrayStackExact.lean)が空配列か 1 要素の最短反例も検証します。 |
| `--array-splice` [splicePair.ts](arrays/splicePair.ts)、[splicePolynomialFault.ts](arrays/splicePolynomialFault.ts) | コピーに対する `splice` と `toSpliced` で、長さと挿入する各値を比較します。全入力の判定により、反例では空配列の挿入値の差か、長さが初めて食い違う入力を示します。 |
| `--array-range` [rangePaint.ts](arrays/rangePaint.ts)、[rangeBoundaryFault.ts](arrays/rangeBoundaryFault.ts) | `reverse`、`toReversed`、`copyWithin`、`fill` を合成し、各出力位置の由来と定数を全長で検査します。反例は配列長と 1 か所の値で表し、より短い全入力での一致も証明します。 |
| `--async-spec` [gap.ts](async/gap.ts) | 任意個の `bigint` 引数の全入力で、履行時の `f_ensures` と拒否時の `f_rejects` を検査します。後者を省略した仕様で拒否が発生すれば反例になります。 |
| `--thenable` [thenable.ts](async/thenable.ts)、[thenableGetter.ts](async/thenableGetter.ts) | `resolve` 中の Proxy と getter、再入、キューに積まれる `then` 呼び出し、複数回の完了要求を扱います。指定した `_ensures` または `_rejects` に対して最終状態と値を確認します。 |
| `--deferred` [deferredSettled.ts](async/deferredSettled.ts)、[deferredAny.ts](async/deferredAny.ts)、[deferredRejects.ts](async/deferredRejects.ts) | 2 組の `Promise.withResolvers` を使い、各 Promise の最初の決着、反応ジョブの順番、`any` の勝者または `AggregateError` の入力順、`allSettled` の各要素を検証します。[deferredAll.ts](async/deferredAll.ts) と [deferredRace.ts](async/deferredRace.ts) は `all` と `race` への登録前後の決着を扱い、[deferredRaceChain.ts](async/deferredRaceChain.ts) では `then`、`catch`、`finally` の処理順と結果も検証します。[deferredPending.ts](async/deferredPending.ts) では全ジョブ処理後にも未決着のままになることを証明し、完了を求める契約を反証します。 |
| `--adoption` [adoption.ts](async/adoption.ts)、[adoptionThrow.ts](async/adoptionThrow.ts) | `then` や `catch` のハンドラーから新たな Promise を返す有限列が対象です。外側の変数、例外、回復、ジョブの順序、指定した履行または拒否を検証します。 |
| `--async-array-find` [arrayFind.ts](async/arrayFind.ts)、[arrayBreak.ts](async/arrayBreak.ts)、[arrayFindBroken.ts](async/arrayFindBroken.ts) | 処理中に変化しない密な `bigint` 配列について、`for await` から `return` や `break` で抜ける処理と、`find` と既定値を使う仕様を照合します。イテレータの取り出し回数と早期終了時の追加の 1 ジョブも証明します。[実行時の比較](differential/async-array-find.md) では例外も扱います。 |
| `--async-array-fold` [arrayFold.ts](async/arrayFold.ts)、[arrayFoldBroken.ts](async/arrayFoldBroken.ts) | `for await` による集計と事後条件の `reduce` を、任意の長さの密な `bigint` 配列について比較します。標準イテレータを使い、処理中の入力変更や他のジョブがないとき、末尾の `done` を含めて `2 × (length + 1)` 個のジョブで集計が終わることを検証します。 |
| `--disposable-stack` [stack.ts](async/stack.ts)、[stackSync.ts](async/stackSync.ts)、[stackReject.ts](async/stackReject.ts) | `use`、`adopt`、`defer` で登録した処理を `move` で移し、逆順に解放します。解放時の `disposed`、再入、複数のエラーを `SuppressedError` にまとめる順序と、呼び出しの最終結果を検証します。 |
| `--regexp-position` [capturePosition.ts](regex/capturePosition.ts)、[astralPosition.ts](regex/astralPosition.ts)、[startPositionFault.ts](regex/startPositionFault.ts) | `exec` または `match` の `?.index ?? -1` が返す最初の位置を検証します。マッチの有無や先頭からの一致を別のテストと照合します。[RegExpPositionExact.lean](RegExpPositionExact.lean) は反例の最短性まで証明します。キャプチャ内容の読み取りは対象外です。 |
| `--regexp-index` [repeatGlobal.ts](regex/repeatGlobal.ts)、[stickyPair.ts](regex/stickyPair.ts)、[stickyBoundFault.ts](regex/stickyBoundFault.ts) | 新しく作った `g` または `y` 付き正規表現に対し、全ての文字列と binary64 の開始位置で、複数回の `test` 後の `lastIndex` の範囲を検証します。[RegExpIndexProgram.lean](RegExpIndexProgram.lean) は同じオブジェクトを別の参照から読んだ結果と、他のプロパティやオブジェクトの保存も扱います。 |
| `--regexp` [binaryWord.ts](regex/binaryWord.ts)、[surrogateFault.ts](regex/surrogateFault.ts) | 本体と仕様がそれぞれ新しい正規表現リテラルで `test` を呼びます。全ての UTF-16 文字列について判定を比較し、不一致の場合はコード単位の長さが最短の反例を証明します。 |
| `--async-iteration` [iteration.ts](async/iteration.ts)、[iterationClose.ts](async/iterationClose.ts) | `for await...of` で最初の取得が完了・拒否するか、本体から `break`、`return`、`throw` で抜ける場合のログ、終了処理、履行値または拒否理由を検証します。 |
| `--async-using` [usingIteration.ts](async/usingIteration.ts)、[usingIterationFallback.ts](async/usingIterationFallback.ts) | 取得したリソースを解放してからイテレーターを閉じます。同期関数へのフォールバック、`SuppressedError` の順序、解放と終了処理で例外が重なる場合を扱います。 |
| `--resources` [resources.ts](async/resources.ts)、[suppressed.ts](async/suppressed.ts) | `using` と `await using` のローカルな解放処理を検査します。同期メソッドへのフォールバック、逆順の解放、Promise ジョブの順序、入れ子の `SuppressedError` の処理、仕様を満たす履行を証明します。 |
| `--returns` [returns.ts](async/returns.ts)、[returnsFinally.ts](async/returnsFinally.ts) | `yield` のあるジェネレーターを再開し、最終的な返り値を `f_returns(input, sent, result)` で検査します。最初の `next` の引数は無視されます。 |
| `--async-returns` [asyncReturnsFinally.ts](async/asyncReturnsFinally.ts) | 非同期ジェネレーターの最終結果の履行を検査します。`finally` 内の `yield` で返り値を保留する場合を含みます。 |
| `--loop` [for.ts](control/for.ts)、[while.ts](control/while.ts)、[doWhile.ts](control/doWhile.ts) | `bigint` の全入力で、繰り返しが停止し、戻り値が仕様を満たすことを検証します。ラベル付きの `break`、`continue`、[switch のフォールスルー](control/switch.ts)、[例外処理](control/catchFinally.ts) も扱います。 |
| `--jsx` [render.tsx](jsx/render.tsx)、[unicode.tsx](jsx/unicode.tsx)、[broken.tsx](jsx/broken.tsx) | `.tsx` を `--jsx react --jsxFactory h --jsxFragmentFactory Fragment` で変換します。固定の純粋な `h`、新しいオブジェクトのデータ属性、子の値、フラグメントを扱い、[評価順](JsxOrder.lean) と戻り値を検証します。[JSX のテキスト](JsxText.lean) は文字参照を解釈してから UTF-16 コード単位で数えます。[属性の有無](jsx/presence.tsx) と空オブジェクトの展開の違いや、[ローカルの関数コンポーネント](jsx/nested.tsx) が集計結果を変換する場合も検証します。[メンバー式と型引数](jsx/member.tsx)、[省略属性](jsx/flags.tsx)、[JSX 式を属性に指定した例](jsx/attribute.tsx) もあります。外部の React ランタイムや DOM は対象外です。 |
| `--jsx-contracts` [contracts.tsx](jsx/contracts.tsx)、[contractsMixed.tsx](jsx/contractsMixed.tsx)、[contractsUnusedBroken.tsx](jsx/contractsUnusedBroken.tsx) | 各コンポーネントと描画関数の直後に `_ensures` を置きます。引数はファクトリが作る新しい `{ value: bigint }` で、反例にはその `value` を表示します。[アフィン式の証明](JsxContracts.lean) で全入力についての等式を確認し、実際の全呼び出しも仕様を満たすことを示します。 |
| `--js-with` [inherited.js](scripts/inherited.js)、[blocked.js](scripts/blocked.js)、[wrongOuter.js](scripts/wrongOuter.js) | 非厳格なスクリプトで `with` 内の `value` の代入先と、全 `bigint` 入力での戻り値を検査します。 |
| `--import-types` [invoice.ts](imports/invoice.ts) [types.d.ts](imports/types.d.ts)、[fault.ts](imports/fault.ts) | [型の参照先](ImportType.lean)を `./types.js` から同じ場所の `types.d.ts` に限定します。`resolution-mode` が `import` と `require` のどちらでもこの 1 ファイルを使います。`import_types_linked`、`import_types_origin`、`import_types_erased` が型注釈、利用した宣言、型消去を検査します。実行時のインポートや一般のパッケージ解決は対象外です。 |
| `--umd` [toolkit.ts](umd/toolkit.ts) [toolkit.d.ts](umd/toolkit.d.ts)、[equals.d.ts](umd/equals.d.ts)、[fault.ts](umd/fault.ts) | `export as namespace` と関数宣言または `export =` に対応します。[UMD モデル](UMDModel.lean) は固定の即時実行関数を読み、CommonJS、AMD、グローバルの順に分岐を調べます。ローダーの判定値が安定し、公開先に書き込めて、AMD の登録と取得にフックがないと仮定します。 |
| `--namespace --project` [shop.ts](namespace/project/shop.ts)、[invoice.ts](namespace/project/invoice.ts) | ES モジュールの名前空間、別名付きインポートと `export * as` を追跡し、非公開の関数も含めて全実装の `bigint` 仕様を検証します。 |
| `--commonjs --project` [app.ts](commonjs/project/app.ts)、[bill.ts](commonjs/project/bill.ts) | 入口からたどれる同一ディレクトリの閉じた非循環グラフを調べます。各モジュールの最終文は `export =`。出力の `require` と公開パスを照合し、[直接実行](NamespaceProjectDirect.lean) でも元の本体と仕様を確認します。 |
| `--overload` [route.ts](overloads/route.ts)、[overlap.ts](overloads/overlap.ts)、[fault.ts](overloads/fault.ts) | 単項の公開関数で、1 個以上のシグネチャと最後の実装全てに引数型と結果型を書きます。プリミティブとオブジェクトの和・交差、`typeof`、真偽値、null 判定を扱います。[全入力への拡張](Overload.lean) を証明し、違反時は両方の実行で同じ反例を確認します。 |
| `--commonjs` [money.ts](commonjs/money.ts)、[member.ts](commonjs/member.ts)、[hiddenFault.ts](commonjs/hiddenFault.ts) | `export =` が指す関数または名前空間と出力 JS の `module.exports` を照合します。公開経路と引数の個数を検査し、選ばれなかった関数や非公開関数にも独立の仕様を要求します。 |
| `--namespace` [nested.ts](namespace/nested.ts)、[classMerge.ts](namespace/classMerge.ts)、[manyFaults.ts](namespace/manyFaults.ts) | 同じスコープにある `_ensures` と全 `bigint` 関数を照合します。非公開関数、入れ子、宣言のマージ、クラスの静的メソッドを含め、完全修飾名ごとに証明と反証を報告します。 |
| `--asserts` [assertObject.ts](objects/assertObject.ts)、[assertTruthy.ts](objects/assertTruthy.ts)、[assertBothFault.ts](objects/assertBothFault.ts) | 正常復帰する全入力で `asserts x` または `asserts x is T` を確認します。非公開の型ガード `x is T` があれば、型と判定の両方向の一致を独立に検証します。 |
| `--enum` [enumSpec.ts](objects/enumSpec.ts)、[enumSigned.ts](objects/enumSigned.ts)、[enumStrings.ts](objects/enumStrings.ts)、[enumFault.ts](objects/enumFault.ts) | ローカルの列挙型と出力 JS の初期化を照合します。数値が重複した場合、逆引きは最後のメンバー名を返します。文字列メンバーには逆引きが生成されません。[const enum](objects/enumConst.ts) は実行しない分岐を含む全ての置換箇所と列挙オブジェクトへの書き込みがないことを[検証します](ObjectEnumErase.lean)。 |
| `--fluent` [fluentSpec.ts](objects/fluentSpec.ts)、[fluentFault.ts](objects/fluentFault.ts) | `this` を返す基底と派生のメソッド、private フィールド、getter を扱います。連鎖の途中で同じオブジェクトを読んだ時点の値と、最終的な参照の同一性を追跡します。 |
| `--class-spec` [classSpec.ts](objects/classSpec.ts) | 継承したアクセサーの呼び出しに対し、結果、基底と派生それぞれの private フィールド、呼び出し順を比較します。加減算と比較の連言から、必要なら [反例](objects/classSpecFault.ts) の入力を計算します。 |
| `--assign-spec` [assignSpec.ts](objects/assignSpec.ts) | 書き込み可能で列挙可能な `x`、`y` を持つ通常のオブジェクトを扱います。引数が同じ参照を指す全パターンで、コピー順、戻り値の同一性、更新後の値を検証します。 |
| `--proxy-spec` [proxySpec.ts](objects/proxySpec.ts) | `set` と `get` の順番、対象プロパティの制約、例外までの更新を検証します。仕様関数は実行前後のスナップショットとトラップの記録を受け取り、`TypeError` を `undefined` として区別します。 |
| `--prototype-spec` [prototypeSpec.ts](objects/prototypeSpec.ts) | 通常のプロトタイプ鎖に対する `Reflect.setPrototypeOf` の再実行、`in` と標準の `instanceof` を検証します。同じ親、非拡張、循環、継承したプロパティの有無を含みます。 |
| `--static-spec` [staticSpec.ts](objects/staticSpec.ts) | 基底と派生の静的初期化ブロックを一度実行し、同名の private フィールドと `#n in this` を区別します。過去の結果に応じて次の入力を決める有限の呼び出し列でも、毎回の更新と結果を検証します。 |
| `--closure` [factory.ts](closures/factory.ts)、[lexical.ts](closures/lexical.ts) | `bigint` の入力で、返された関数の捕捉変数への書き込み、`bind`、`call`、密な配列での `apply`、アロー関数が外側から受け継ぐ `this` を検証します。 |
| `--array-methods` [pipeline.ts](arrays/pipeline.ts) | 密な `readonly bigint[]` に対する `filter`、`map`、初期値つき `reduce` の結果を仕様の畳み込みと比較します。空配列の初期値と、任意の要素に対する 1 回の更新を証明します。 |
| `--array-search` [arrayFind.ts](arrays/arrayFind.ts)、[arrayLastMatch.ts](arrays/arrayLastMatch.ts) | 条件に一致する要素の有無を `some`、`every`、`find`、`findLast` などで調べる仕様を、空配列や短絡を含めて検証します。 |
| `--array-indexed` [indexedMap.ts](arrays/indexedMap.ts) | 添字を参照する `map` の連鎖で、長さの保存と各要素の仕様を、ネイティブ配列に収まるすべての密な入力について検証します。 多項式と添字の一次比較による分岐では、[最短の反例](arrays/indexedBoundaryFault.ts) まで判定します。 |
| `--consume` [consume.ts](async/consume.ts)、[consumeFirst.ts](async/consumeFirst.ts) | 非公開の非同期ジェネレーターを `for await...of` で消費し、完了と `bigint` 結果の仕様を証明します。早期終了時の `return`、`finally`、拒否も実行に含みます。 |
| `--array-read` [arrayRead.ts](arrays/arrayRead.ts)、[arrayLast.ts](arrays/arrayLast.ts) | 穴のない `readonly bigint[]` と任意の `number` に対し、`length`、`at`、添字、分岐の結果を比較します。添字の安全性も実装と仕様の両方で検証します。 |
| `--collection-spec` [keys.ts](objects/keys.ts)、[entries.ts](objects/entries.ts)、[spread.ts](objects/spread.ts) | 列挙とコピーの結果の長さを実行前のキー数と比較する `_ensures` を全入力で検査します。大小や等値の比較、条件式、`Object.keys` と `Reflect.ownKeys` を使用できます。 |
| `--async-queue` [queuedArithmetic.ts](async/queuedArithmetic.ts)、[queuedReturn.ts](async/queuedReturn.ts)、[queuedThrow.ts](async/queuedThrow.ts)、[queuedBroken.ts](async/queuedBroken.ts) | async generator に対して完了を待たずに複数の要求を送ります。関数は Promise の配列を返し、`_responses` は決着後の観測値を要求順に受け取ります。[証明](AsyncGeneratorQueueContract.lean) では拒否理由、`done`、値、`finally` の中の `yield` を検証します。 |
| `--async-yields` [asyncYields.ts](async/asyncYields.ts) | 閉じた非同期ジェネレーターの各 `yield` に `_yields` を適用します。プリミティブを渡す有限の要求列、FIFO の順序、完了までジョブを処理したときの結果と各途中経過を検証します。 |
| `--yields` [yields.ts](async/yields.ts) | `f_yields(x: bigint, value: bigint): boolean` を、任意の有限の要求履歴で `done: false` として観測される各値について検査します。各入力について少なくとも 1 値を生成して完了する履歴が必要です。 |
| `--for-of` [forOf.ts](control/forOf.ts)、[forOfProduct.ts](control/forOfProduct.ts) | 密な `readonly bigint[]` と標準のイテレーターを仮定し、任意の有効な配列長で反復の順序と停止、初期値付き `reduce` を使う仕様との一致を検証します。[反例](control/forOfFault.ts) は `[0n, 1n]` です。 |
| `--destructure` [destructuring.ts](objects/destructuring.ts) | 閉じたデータリテラルからの配列・オブジェクトの分割、ネスト、要素の省略、既定値、rest と spread を扱います。密な配列の標準反復と own データプロパティを仮定します。 |
| `--async` [recover.ts](async/recover.ts) | 1 個の `bigint` 引数を取る `async` 関数が、実装した `await` と `try/catch/finally` の規則で有限回のジョブ処理後に `bigint` で履行され、`_ensures` が真になります。 |
| `--async-chain` [returnAwait.ts](async/returnAwait.ts) | `return await` では拒否が `catch` に入り、負数の入力でも仕様が成立します。[同じ Promise を直接返す例](async/returnBare.ts) の入力 `-1n` は `1n` を理由に拒否されます。ジョブの順序と `finally` も検証します。 |
| `--promise` [then.ts](async/then.ts) と [finally.ts](async/finally.ts) | `Promise.resolve` または `Promise.reject` から有限の `then`、`catch`、`finally` をつなぎ、履行値と仕様を検査します。引数を捕捉する算術式、条件分岐、例外に対応します。 |

[JSX を返すコンポーネント](jsx/bodyContracts.tsx) は、それ以前に宣言したコンポーネントを呼び出せます。[呼び出し順の証明](JsxComponents.lean) はレンダラーに加え、関数本体に現れる子要素やファクトリの完了順も扱います。

`--commonjs --project` と `--commonjs-project` は同じ動作です。入口の前に `--emit-js-dir 新規ディレクトリ` または `--match-js-dir 既存ディレクトリ` を指定できます。[依存順](NamespaceProjectGraph.lean) は依存先の初期化が完了してから利用する場合に限定します。循環、ローダーフック、外部パッケージは対象外です。

`--namespace-project` は `--namespace --project` と同じです。`--batch --project --namespace` では入口ごとに別のグラフを検証します。同一ディレクトリにある `.ts` を `./名前.js` で参照する非循環グラフに対応します。`--emit-js-dir` と `--match-js-dir` も利用できます。[名前解決の証明](NamespaceExportOrigins.lean) は、TS と出力 JS の両方から参照元をたどり、同じ宣言に至ることを確かめます。`shop.ts` では 4 モジュールにある 6 件の仕様が成立します。`invoice.ts` では内部の `adjustments.ts.offset` と公開した `invoice.ts.total` に同じ入力 `0n` で反例が見つかります。

[名前空間の読み取り](NamespaceRead.lean) は TS のスコープと出力 JS の初期化処理を照合します。各関数の本体は `bigint` のリテラル、加減乗算、検証対象の関数呼び出しからなる多項式を返し、仕様は戻り値が別の多項式と等しいことを要求します。[判定器](NamespacePolynomial.lean) は、差の多項式の各変数の次数から格子点を選びます。全格子点で差がゼロなら、任意の整数入力でもゼロになることを証明しています。1 関数で格子点が 4,096 個、または格子点数と式のノード数の積が 65,536 を超えると検証を拒否します。入力値の大きさに探索上の上限はありません。[privateFault.ts](namespace/privateFault.ts) は `main()` が正しく、非公開関数に違反があります。

[アサーションの検証](Assertions.lean) は、対応する条件式の結果が入力の型、真偽値への変換、呼び出し可能かどうかで決まることを証明します。通常のオブジェクト、呼び出し可能なオブジェクト、`null` を区別します。正常復帰のときには宣言どおりの絞り込みが成立しなければなりません。適合する入力で例外を投げることは許されます。[assertGuardFault.ts](objects/assertGuardFault.ts) は数値を誤って除外するガードの例で、アサーション自体は正しいままです。プロパティアクセス、型変換のフック、ブラウザの HTMLDDA は対象外です。

[正規表現の読み取り](RegExpParse.lean) は選択、グループ、文字クラス、量指定子、境界 `^` と `$`、ドットと `s`、`u`、`m` フラグの組み合わせに対応します。[emojiRange.ts](regex/emojiRange.ts) は補助平面の文字範囲、[lineFault.ts](regex/lineFault.ts) は行境界を扱います。[insideWord.ts](regex/insideWord.ts) は `\b` と `\B` による語境界を扱います。正規表現の 3 モードは[肯定、否定、入れ子の先読み](regex/nestedAhead.ts)、[可変長の後読み](regex/positiveBehind.ts)、[先読みの中の後読み](regex/crossBehind.ts) にも対応します。後読み内部のアサーション、先読みや後読みを含む部分式への直接の量指定、後方参照は対象外です。位置を読むモードでは `g` と `y` のないリテラルと標準のマッチ処理を仮定します。Unicode モードでも位置は UTF-16 コード単位で数えます。パターンは 1,024 文字、展開後は 128 ノードまでです。入力文字列には探索用の長さ制限を加えません。[判定器](RegExpDecision.lean) は 2 つのオートマトンの状態の組を幅優先でたどります。標準の `RegExp.prototype.test` と `exec` を仮定し、旧式の静的プロパティや実装のメモリ上限を観測しません。

`i` は [ASCII の大小文字](RegExpFold.lean) を扱い、`iu` では [ſ と K](regex/caseUnicode.ts) もそれぞれ s と k に対応します。入力は任意の UTF-16 列です。パターン内の範囲は ASCII、対応する空白、サロゲート、U+1F300〜U+1FAFF などに限定し、未対応の大小文字変換が必要になる式は拒否します。`--regexp-position` では [2 つの検索](regex/orderPosition.ts) の `?.index ?? -1` 同士も `===` または [`!==`](regex/unequalPosition.ts) で比較できます。

`--stateful` では `f_ensures` の引数は元の引数、宣言順の旧値、結果、宣言順の新値です。省略可能な `f_throws` では結果を外します。現在許可できる例外は `RangeError` です。[update.ts](state/update.ts) の `x = 0n` では除算までの `a` の変更が残り、`b` は元の値です。[Stateful.lean](examples/Stateful.lean) は複数回の呼び出しの書き込み順を証明します。

`--heap` の仕様は、同一参照を表す真偽値、金額、左右の旧値、左右の新値の順です。[Heap.lean](examples/Heap.lean) は左右が異なる場合と同じ場合、2 回の書き込みの順序、他の場所の保存を証明します。[aliasBug.ts](objects/aliasBug.ts) は同一参照で破れる仕様です。

`--loop`、`--async`、`--async-chain`、`--promise`、`--destructure` では公開関数 1 個と非公開の `f_ensures(x: bigint, result: bigint): boolean` を受け付けます。入力はすべての整数です。反例の探索には小さい値とリテラル付近の候補を使います。探索が外れても全称証明が完成しなければ成功しません。反例では `_witness` と `_output` で入力と実際の完了を検査します。[finallyBroken.ts](async/finallyBroken.ts) では入力 `1n` で後処理が `0n` を返しても、元の履行値 `1n` が保存されます。[thenReject.ts](async/thenReject.ts) では `2^128 + 1` での拒否を確認できます。

### 非厳格なスクリプトと JSX ファクトリ

`--js-with` は [with 文](https://tc39.es/ecma262/multipage/ecmascript-language-statements-and-declarations.html#sec-with-statement) が使える古典的な JS スクリプトを直接読みます。型検査と JS の再出力は行いません。[環境レコードの規則](https://tc39.es/ecma262/multipage/executable-code-and-execution-contexts.html#sec-object-environment-records-hasbinding-n) に従い、[モデル](WithEnvironment.lean) は新しいオブジェクトの書き込み可能なデータプロパティ、1 段の継承、`Symbol.unscopables` による遮蔽、外側の束縛を区別します。任意の getter、Proxy、動的なスコープ変更は対象外です。

[JSX の集計例](jsx/reducerContracts.tsx) では、初期値に続き、子を左から右に処理します。[係数を求める証明](JsxFactory.lean) により、集計の各ステップで累積値と子の値の両方に別々の整数係数を指定できます。`--jsx-contracts` では各コンポーネントの結果と描画全体の仕様を検証します。

### 列挙、配列、クラス、ジェネレーター

[長さの仕様](ObjectCollectionsContract.lean) は、列挙可能な自分自身の文字列キー数、すべての自分自身のキー数、結果の長さを比較します。各操作で可能な大小関係を検査し、反例では [該当するオブジェクト](ObjectCollectionsWitness.lean) を構成して両方のテキストから実行します。[ownKeysFault.ts](objects/ownKeysFault.ts) は列挙可能な文字列キーが 0 個、全キーが 1 個のときに失敗します。[values.ts](objects/values.ts)、[ownKeys.ts](objects/ownKeys.ts)、[inheritedKeys.ts](objects/inheritedKeys.ts) も参照してください。

値を読む操作とスプレッドでは、読み取るプロパティが通常のデータプロパティであることを仮定します。配列は表現可能な長さを仮定し、メモリ不足は扱いません。getter を含むスプレッドの [実行順の差](differential/spread-order.md) は別に記録します。

[配列検索](EcmaArraySearchExact.lean)では、条件式から符号や剰余の変化点を求め、対象範囲の全入力を検証します。[二次式の反例](arrays/arraySquareFault.ts) は `[123456789n]` です。[畳み込み](EcmaArrayMethodsExact.lean)では、累積値を定数倍して多項式を加えるなどの対応する更新を検証します。倍率が異なっても [初期値が変化しない例](arrays/pipelineFixed.ts) は成立します。[2 要素が必要な反例](arrays/pipelinePairFault.ts) は 1 要素以下で差が出ないことも証明します。これら 2 つの判定器では重複排除前の候補数の上界が 8,192 以下の場合に候補を生成します。範囲外では既存の全称証明も試し、検証に成功した場合だけ成立と判定します。

[配列専用の判定器](EcmaArrayDecision.lean) は、空配列、範囲内、その他に分けて全入力を証明します。[負の添字](arrays/arrayReadFault.ts) のほか、[実装](arrays/arrayBoundsFault.ts) や [仕様](arrays/arraySpecFault.ts) の範囲外アクセスを区別します。範囲外の添字で JS が `undefined` を返したときも、安全な添字を要求する検証条件は成立しません。配列の穴、独自プロトタイプ、Proxy はこのモードの対象外です。

`--class-spec` の仕様関数は `(delta: bigint, result: bigint)`、またはこれに `baseValue: bigint, childValue: bigint, calls: string` を追加した形です。後半 3 個は [実行後のヒープと履歴から抽出する観測値](ObjectClassSpec.lean) です。検証対象の関数には private フィールドを外部から読む機能を追加しません。

[ジェネレーターの履歴](GeneratorYieldHistory.lean) は `next`、`throw`、`return` の順序と `finally` を扱います。受け取った値により分岐したり、その値をそのまま生成したりするプログラムはこの仕様検証の対象外です。[yieldsBroken.ts](async/yieldsBroken.ts) は `-2n` で `[-2n, -1n, 4n]` を生成し、`finally` の `4n` が上限を超えます。

[同期](GeneratorYieldCounterexample.lean) と [非同期](AsyncGeneratorYieldCounterexample.lean) の反例には、仕様を破る値を含む履歴か、その入力ではどの許可された履歴でも値が出ないことの証明を付けます。[asyncYieldsBroken.ts](async/asyncYieldsBroken.ts) の入力 `-2n` では、`finally` の `4n` が違反します。[asyncYieldsEmpty.ts](async/asyncYieldsEmpty.ts) の入力 `0n` では、値が 1 個以上あるという条件が破れます。

### ループの証明と反例

`--loop` では関数、`f_ensures` に続けて、ループの不変条件を `f_invariant` に書きます。引数は元の入力、宣言順のローカル変数です。`for` の初期化で宣言する変数は最後に置きます。[for.ts](control/for.ts) での順番は `x, total, i` です。比較式から終了までの距離を取り、初回に不変条件が成り立つこと、継続時に条件が保存されて距離が減ること、各出口で仕様が成り立つことを証明します。[switchLoop.ts](control/switchLoop.ts) は分岐からどのループを抜けるかも検査します。

反例探索の上限は [LoopRead.lean](LoopRead.lean) の `probeLimit` で 256 ステップです。上限に達しても反例とは判定しません。成功の証明に反復回数の一律の上限はありません。[loopFault.ts](control/loopFault.ts) は入力 `3n` で `2n` を返します。[throwFault.ts](control/throwFault.ts) は入力 `-1n` で未捕捉の例外を投げ、`finally` の `7n` がそれ以前の例外を置き換えます。どちらも `¬ ProgramCorrect` が証明されます。

## 実行規則に沿った固定の保証

次のモードでは `_ensures` を追加せず、対応する完全なモジュールを渡します。生成された `_pair` は TS と出力 JS の独立した読み取り、`_export` は公開名、`_program` は表の保証です。任意の性質を追加で証明するために、これらを Lean から利用できます。

| コマンドの引数 | 対象と保証 |
| --- | --- |
| `--class proofs/objects/class.ts` | [親子の 2 クラス](ObjectClassRead.lean) を新しい領域で構築し、同じ綴りの private フィールドを区別します。`super` で呼ぶ getter と setter の実際の receiver、書き込み、結果と呼び出し順を検証します。 |
| `--object-assign proofs/objects/assign.ts` | [通常オブジェクト](ObjectAssignRead.lean) に列挙可能で書き込み可能な `x` と `y` を持たせ、複数のコピー元、別名参照、`null`、`undefined` での最終状態と結果を検証します。 |
| `--collections proofs/objects/collection.ts` | 通常オブジェクトに対する `Object.keys`・`values`・`entries`、`Reflect.ownKeys`、`for-in` によるキーの収集、スプレッドの順序と内容を [実行規則](ObjectCollections.lean) に従って検証します。 |
| `--define proofs/objects/define.ts` | [データプロパティ](ObjectDefineRead.lean) や [アクセサー](objects/defineAccessor.ts) の記述子を通常オブジェクトに適用します。変更できないときの `Object.defineProperty` の例外と `Reflect.defineProperty` の `false` を区別します。 |
| `--delete proofs/objects/delete.ts` | 通常オブジェクトの strict モードの `delete` と [Reflect.deleteProperty](objects/deleteReflect.ts) を扱います。文字列・シンボルのキー、削除不可のときの結果と例外、削除後に残るキーの順序を検証します。 |
| `--for-in proofs/objects/forIn.ts` | [有限のプロトタイプ鎖](ForInRead.lean) の列挙可能な文字列キーに対する処理です。反復中の構造が安定し、値は `bigint` とします。列挙不可の own キーが隠す継承元の同名キー、重複、シンボルを除きます。 |
| `--combinator proofs/async/all.ts` | [all](async/all.ts)、[allSettled](async/allSettled.ts)、[any](async/any.ts)、[race](async/race.ts) について、`bigint` 式と標準の `Promise.resolve`・`reject` からなる密な配列リテラルを検査します。すべての整数入力について、[空の race](async/raceEmpty.ts) はジョブを処理し終えても保留です。 |
| `--proxy proofs/objects/proxy.ts` | [閉じた get と set トラップ](ObjectProxyRead.lean) について、ターゲットの `x` と `y` が own の `bigint` データプロパティであるときの結果、例外、変更済みの状態を検証します。列挙可能性、変更可能性、書き込み可否の各フラグも考慮します。 |
| `--prototype proofs/objects/prototype.ts` | [全エクスポート](ObjectPrototypeRead.lean) が有限のプロトタイプ鎖で `Object.setPrototypeOf` 後に読む値、または `Reflect.setPrototypeOf` の成否を検証します。循環を作る変更、拡張不可のオブジェクト、対応する getter の場合を含みます。 |
| `--for-await proofs/async/forAwait.ts` | [読み取ったループ](ForAwaitRead.lean) が同じイテレーター、初期状態、取り出し回数とジョブ数で TS と JS の同じ実行結果を与えることを証明します。[空または 1 要素](ForAwaitFirst.lean) のモデル化した非同期イテレーターについて、任意の `bigint` 値、終了メソッドの有無や例外・拒否を含め、完了内容と処理回数を検証します。 |
| `--delegate proofs/async/delegate.ts` | [yield* による委譲](GeneratorDelegateRead.lean) で、委譲先が [イテレーターの不変条件](GeneratorDelegateHistory.lean) を保つなら、任意の有限の要求列に対して履歴と最終状態が存在し、各要求に 1 件の応答があることを証明します。 |
| `--generator proofs/async/generator.ts` | [同期ジェネレーター](GeneratorRead.lean) への任意の有限の `next`、`throw`、`return` の履歴で、要求数に一致する応答、最終状態、ヒープ保存を検証します。 |
| `--async-generator proofs/async/async-generator.ts` | [非同期ジェネレーター](AsyncGeneratorRead.lean) の各スケジュールで TS と JS の実行が対応し、閉じた有限個のプリミティブ要求についてキューを処理し終えられることを検証します。 |

閉じたモデルでは組み込み関数は変更されず、外部からのコードの差し替えや並行したヒープ変更はないものとします。[Promise.lean](Promise.lean) では配送順を明示し、[PromiseFinally.lean](PromiseFinally.lean) では後処理が作る追加ジョブを追います。未解決の外部 thenable やスケジューラーが永久に実行しないジョブの完了は保証しません。より一般的な [Proxy を通じたコピー](ObjectProxyAssign.lean)、[Promise の組合せ](PromiseCombinators.lean)、[yield*](GeneratorDelegate.lean) の定理には、専用 CLI が読み込める構文より広い範囲もあります。

## 証明書から別の証明を検査する

上の手順で自分が生成した証明書を使用します。各ファイル内の定義が重なるため、例ごとに別の Lean プロセスで読みます。

```sh
cd proofs
export LEAN_PATH="$PWD/../target"
for name in Runtime Stateful Heap
do
    lean -j1 -DwarningAsError=true --root="$LEAN_PATH" -o "$LEAN_PATH/${name}Certificate.olean" "$LEAN_PATH/${name}Certificate.lean" || exit 1
    lean -j1 -DwarningAsError=true "examples/$name.lean" || exit 1
done
```

構文の一覧は `ts-verify --harness --syntax --json` で、固定プログラムを用いた Node との照合は `ts-verify --harness --node --json` で確認できます。どちらの件数も全入力の証明数に加算しません。[エンジンごとの反復終了時の差](differential/for-await.md) も確認できます。
