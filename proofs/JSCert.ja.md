# JSCert と JSRef の実行規則を読む

[JSCert](https://github.com/jscert/jscert/tree/891828c11308350836cdb8e832e4d00ed3019d9c) は ECMAScript 5 の実行規則を Coq の関係として定義し、JSRef はその規則に沿って計算する参照インタプリタです。[原論文](https://doi.org/10.1145/2578855.2535876) は両者を結ぶ証明と Test262 によるテストを区別しています。以下は 2024 年 2 月 5 日のコミット `891828c11308350836cdb8e832e4d00ed3019d9c` のソースを調べた結果です。

[独立プロジェクトの初期設計](../docs/design/javascript-lean/README.md)には、[短絡規則の移植と接続定理](../docs/design/javascript-lean/jscert.md)、単独実行できるハーネス、KPI、CI の例があります。

## このリポジトリの実装

[EcmaRules.lean](EcmaRules.lean) の実行関係と [EcmaInterpreter.lean](EcmaInterpreter.lean) の実行器を Lean 4 で定義しました。JSCert の Coq コードを組み込む依存関係はありません。[EcmaTermination.lean](EcmaTermination.lean) は静的な呼び出しグラフに関する前提のもとで実行回数の上限を与えます。[EcmaEvalComplete.lean](EcmaEvalComplete.lean) で、対応する計算の結果を実行規則と照合します。

[EffectProgram.lean](EffectProgram.lean) では例外発生前の書き込み順を、[ObjectModel.lean](ObjectModel.lean) では参照とヒープを、[Promise.lean](Promise.lean) ではジョブキューをモデル化します。実際の TS と出力 JS のどちらからも同じ宣言と実行が得られることをモードごとに確認します。[検証の対象と制約](Operations.ja.md) と [Node との有限の照合](differential/README.md) に再現手順があります。

## 何を証明しているか

[`run_javascript_correct_num`](https://github.com/jscert/jscert/blob/891828c11308350836cdb8e832e4d00ed3019d9c/coq/JsCorrectness.v#L5893-L5943) の主張を式にすると、任意の再帰の深さの上限 `n`、構文木 `p`、結果 `o` について、次が成り立ちます。

```text
run_javascript (runs n) p = result_out o  →  red_javascript p o
```

左辺は JSRef の計算結果で、右辺は JSCert の規則からその結果を導けるという命題です。この向きの健全性だけからは、結果が必ず得られること、結果の一意性、特定の JavaScript エンジンとの一致は導けません。

[`run_javascript` と `runs`](https://github.com/jscert/jscert/blob/891828c11308350836cdb8e832e4d00ed3019d9c/coq/JsInterpreter.v#L2982-L3025) は初期状態を作り、宣言を束縛してプログラムを評価します。再帰の上限に達した場合の `result_bottom`、未実装の `result_not_yet_implemented`、内部の不整合を表す `result_impossible` は、いずれも上の前提を満たしません。[結果型の定義](https://github.com/jscert/jscert/blob/891828c11308350836cdb8e832e4d00ed3019d9c/coq/JsInterpreterMonads.v#L61-L135) では、JavaScript の `throw` は実行結果として扱えます。上限に達しただけでは、例外も無限ループも結論できません。

## 関数呼び出しを追う

[`red_javascript`、`red_prog`、`red_stat`、`red_expr`、`red_spec`](https://github.com/jscert/jscert/blob/891828c11308350836cdb8e832e4d00ed3019d9c/coq/JsPrettyRules.v#L64-L82) は相互に定義されています。式の評価途中で得た参照や値を[中間構文](https://github.com/jscert/jscert/blob/891828c11308350836cdb8e832e4d00ed3019d9c/coq/JsPrettyInterm.v#L54-L97) に渡し、次の規則が処理します。これが論文でいう pretty-big-step です。[実行コンテキスト](https://github.com/jscert/jscert/blob/891828c11308350836cdb8e832e4d00ed3019d9c/coq/JsSyntax.v#L553-L589) は字句環境や `this` を持ち、[状態と完了結果](https://github.com/jscert/jscert/blob/891828c11308350836cdb8e832e4d00ed3019d9c/coq/JsSyntax.v#L653-L721) はヒープと、通常終了・`return`・`throw`・`break`・`continue` の区別を保持します。

| 処理 | Coq の規則と実装 | 現行 ECMAScript で確認する点 |
| --- | --- | --- |
| `f(x)` | [`red_expr_call`](https://github.com/jscert/jscert/blob/891828c11308350836cdb8e832e4d00ed3019d9c/coq/JsPrettyRules.v#L1010-L1060) と [`run_expr_call`](https://github.com/jscert/jscert/blob/891828c11308350836cdb8e832e4d00ed3019d9c/coq/JsInterpreter.v#L1996-L2027) は呼び出し先を評価し、参照から値を取り出して、引数を順に評価します。 | [ES5.1 §11.2.3](https://262.ecma-international.org/5.1/#sec-11.2.3) では呼び出し可能か調べた後に `this` を決定します。現行の [EvaluateCall](https://tc39.es/ecma262/multipage/ecmascript-language-expressions.html#sec-evaluatecall) では引数の評価前に決定します。 |
| 通常関数の本体 | [`red_spec_entering_func_code_3`](https://github.com/jscert/jscert/blob/891828c11308350836cdb8e832e4d00ed3019d9c/coq/JsPrettyRules.v#L2608-L2614) が関数の保存した環境を外側に持つ新しい環境を割り当て、仮引数などを束縛します。 | [通常関数の内部呼び出し](https://tc39.es/ecma262/multipage/ordinary-and-exotic-objects-behaviours.html#sec-ecmascript-function-objects-call-thisargument-argumentslist) で呼び出し元と関数本体の環境を分けます。 |
| `return e` | [`red_stat_return_some`](https://github.com/jscert/jscert/blob/891828c11308350836cdb8e832e4d00ed3019d9c/coq/JsPrettyRules.v#L447-L458) が値を伴う `return` を作ります。[関数の境界](https://github.com/jscert/jscert/blob/891828c11308350836cdb8e832e4d00ed3019d9c/coq/JsPrettyRules.v#L3146-L3171) がその値を呼び出し結果に変え、本体の末尾に到達した場合は `undefined` を返します。 | [完了レコード](https://tc39.es/ecma262/multipage/ecmascript-data-types-and-values.html#sec-completion-record-specification-type) を使うと、途中の `return` と呼び出し元まで伝わる例外を区別できます。 |
| 短絡と分岐 | [論理式と条件式](https://github.com/jscert/jscert/blob/891828c11308350836cdb8e832e4d00ed3019d9c/coq/JsPrettyRules.v#L1455-L1493) と [JSRef の二項演算](https://github.com/jscert/jscert/blob/891828c11308350836cdb8e832e4d00ed3019d9c/coq/JsInterpreter.v#L1887-L1900) は左辺を先に評価します。 | [論理演算子](https://tc39.es/ecma262/multipage/ecmascript-language-expressions.html#sec-binary-logical-operators) は選ばれたオペランドの値を返します。[条件演算子](https://tc39.es/ecma262/multipage/ecmascript-language-expressions.html#sec-conditional-operator) は選ばれた側だけを評価します。 |
| `===` | [`red_expr_binary_op_strict_equal`](https://github.com/jscert/jscert/blob/891828c11308350836cdb8e832e4d00ed3019d9c/coq/JsPrettyRules.v#L1428-L1435) と型変換を伴う等価比較の規則は別々です。 | [IsStrictlyEqual](https://tc39.es/ecma262/multipage/abstract-operations.html#sec-isstrictlyequal) に従うと `0n === 0` は偽で、`+0 === -0` は真です。 |

## ES5 から拡張する箇所

例えば JavaScript の `0n && (1n / 0n)` は [ToBoolean](https://tc39.es/ecma262/multipage/abstract-operations.html#sec-toboolean) で左辺が偽と判定されるので `0n` を返します。左辺を `1n` に変えると右辺の評価で `RangeError` が発生します。この例には上記の短絡規則に加えて、ES5 にない [BigInt の除算](https://tc39.es/ecma262/multipage/ecmascript-data-types-and-values.html#sec-numeric-types-bigint-divide) が必要です。商はゼロ方向へ丸め、[剰余](https://tc39.es/ecma262/multipage/ecmascript-data-types-and-values.html#sec-numeric-types-bigint-remainder) はその商から定めます。[算術演算の型判定](https://tc39.es/ecma262/multipage/ecmascript-language-expressions.html#sec-applystringornumericbinaryoperator) により、`1n + 1` は `TypeError` です。

[アロー関数](https://tc39.es/ecma262/multipage/ecmascript-language-functions-and-classes.html#sec-arrow-function-definitions) の `this` は外側の環境で決まります。[モジュール環境](https://tc39.es/ecma262/multipage/executable-code-and-execution-contexts.html#sec-module-environment-records) の import は他のモジュールの束縛を参照します。ES5 の通常関数や大域コードに単純に読み替えると、これらの違いが失われます。

## 原典の検査範囲

- 入力は構文木です。[`parse` と `parse_pickable`](https://github.com/jscert/jscert/blob/891828c11308350836cdb8e832e4d00ed3019d9c/coq/JsCommon.v#L1356-L1361) は公理で、[抽出時の実装](https://github.com/jscert/jscert/blob/891828c11308350836cdb8e832e4d00ed3019d9c/coq/JsInterpreterExtraction.v#L219-L225) は外部パーサーを呼びます。ソース文字列から構文木への対応には別の検証が必要です。
- [数値モデル](https://github.com/jscert/jscert/blob/891828c11308350836cdb8e832e4d00ed3019d9c/coq/JsNumber.v#L9-L58) は Flocq の binary64 を使っています。この版では減算や数値と文字列の相互変換などが `Parameter` として残っています。
- [依存関係](https://github.com/jscert/jscert/blob/891828c11308350836cdb8e832e4d00ed3019d9c/opam#L24-L33) は Coq 8.4 系と OCaml 4.02 以上 4.04 未満を指定しています。[開発用の手順](https://github.com/jscert/jscert/blob/891828c11308350836cdb8e832e4d00ed3019d9c/README.org#L146-L170) では一部の補題を `Admitted` で閉じ、証明を検査するビルドで `Qed` に戻します。ここでは Coq の再ビルドや全補題の再検査は行っていません。
