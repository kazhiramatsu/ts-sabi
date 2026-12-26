# JSCert から何を引き継ぐか

[初期設計](README.md) · [意味論](semantics.md) · [テストと再現手順](harness.md)

[原論文 A Trusted Mechanised JavaScript Specification](https://www.chargueraud.org/research/2013/js/jscert_popl.pdf) と [Coq 実装 891828c](https://github.com/jscert/jscert/tree/891828c11308350836cdb8e832e4d00ed3019d9c) を参照した。対象は ES5 系。今回行ったのは論文とソースの読解で、旧 Coq 環境の再構築や全証明の再検査は行っていない。

JSCert は実行規則を関係として表し、JSRef はその計算を行う参照インタプリタを提供する。論文では両者の対応の証明と Test262 による実行検査を組み合わせている。新プロジェクトでも、規格を正しく読み取ったか、実行器が規則を守るか、特定のプログラムが利用者の仕様を満たすかを別々に確認する。

## 健全性の向き

[JsCorrectness.v の最後の系](https://github.com/jscert/jscert/blob/891828c11308350836cdb8e832e4d00ed3019d9c/coq/JsCorrectness.v#L5927-L5943) の中心は次の含意である。

```text
run_javascript (runs n) p = result_out o  →  red_javascript p o
```

実行器が結果を返したとき、関係からその結果を導出できる。たとえば常に予算切れを返す実行器でも、この含意だけは満たし得る。このため新プロジェクトでは有限の導出から十分な予算での実行を示す方向と、全入力で導出が存在することを追加する。決定性を示すと、ある入力で許されない結果を得たことが反証になる。

| Coq で確認した箇所 | Lean で採用する設計 | 誤りを検出する例 |
| --- | --- | --- |
| [相互に定義した導出規則](https://github.com/jscert/jscert/blob/891828c11308350836cdb8e832e4d00ed3019d9c/coq/JsPrettyRules.v#L64-L82) と [中間構文](https://github.com/jscert/jscert/blob/891828c11308350836cdb8e832e4d00ed3019d9c/coq/JsPrettyInterm.v#L54-L97) | pretty-big-step の「次に何を評価するか」を独立したスタックフレームにする。M0 は式だけの大ステップ、M1 は 1 ステップを独立に検査 | 左辺が偽の短絡式で、右辺の例外が発生してはいけない |
| [式・文・呼出し等の対応条件](https://github.com/jscert/jscert/blob/891828c11308350836cdb8e832e4d00ed3019d9c/coq/JsCorrectness.v#L62-L152) と [再帰深さに関する証明](https://github.com/jscert/jscert/blob/891828c11308350836cdb8e832e4d00ed3019d9c/coq/JsCorrectness.v#L5893-L5926) | 個々の演算に `Step ↔ tick` を要求。終了した導出に対して予算を増やしても結果は同じ | 予算を 1 減らして未完了、増やしても完了値が不変 |
| [実行器の結果型](https://github.com/jscert/jscert/blob/891828c11308350836cdb8e832e4d00ed3019d9c/coq/JsInterpreterMonads.v#L61-L83) | JS の完了と、予算切れ・対象外・内部失敗を別の型で表す | ゼロ除算は言語上の例外、時間切れは未判定 |
| [関数呼出し](https://github.com/jscert/jscert/blob/891828c11308350836cdb8e832e4d00ed3019d9c/coq/JsPrettyRules.v#L1012-L1060) と [JSRef](https://github.com/jscert/jscert/blob/891828c11308350836cdb8e832e4d00ed3019d9c/coq/JsInterpreter.v#L1996-L2027) | 呼出し先、参照、引数、呼出しの順を追跡。現代の `this` の決定時点は [EvaluateCall](https://262.ecma-international.org/16.0/#sec-evaluatecall) に合わせる | 使われない実引数が投げた場合も、関数本体には入らない |
| [状態と完了](https://github.com/jscert/jscert/blob/891828c11308350836cdb8e832e4d00ed3019d9c/coq/JsSyntax.v#L653-L721) と [try/finally](https://github.com/jscert/jscert/blob/891828c11308350836cdb8e832e4d00ed3019d9c/coq/JsPrettyRules.v#L685-L728) | 制御の巻き戻し時に保留した完了と現在の状態を分ける。finally 専用フレームを用意 | `try { return 1 } finally { return 2 }` の結果は 2 のみ。[規格の完了処理](https://262.ecma-international.org/16.0/#sec-try-statement-runtime-semantics-evaluation)を独立に検査 |

## 同じ前提を持ち込まない箇所

- [構文解析の公理](https://github.com/jscert/jscert/blob/891828c11308350836cdb8e832e4d00ed3019d9c/coq/JsCommon.v#L1356-L1361)と[抽出時の外部パーサー](https://github.com/jscert/jscert/blob/891828c11308350836cdb8e832e4d00ed3019d9c/coq/JsInterpreterExtraction.v#L219-L225)がある。原文の証明を名乗る段階では、固定した文法で原文すべてを読めたことと宣言の対応を定理の一部にする。
- [Flocq と数値演算の宣言](https://github.com/jscert/jscert/blob/891828c11308350836cdb8e832e4d00ed3019d9c/coq/JsNumber.v#L1-L58)には変換等のパラメーターがある。初版は [BigInt 除算](https://262.ecma-international.org/16.0/#sec-numeric-types-bigint-divide) と [ToBoolean](https://262.ecma-international.org/16.0/#sec-toboolean) から始める。Number の導入時は binary64、NaN、符号付きゼロ、文字列変換を明示的に扱う。
- [開発時と証明検査時のビルドの違い](https://github.com/jscert/jscert/blob/891828c11308350836cdb8e832e4d00ed3019d9c/README.org#L146-L175)を踏まえ、CI は新しいディレクトリで毎回定理の型と依存公理を検査する。古いコード中の `Admitted` の有無だけでは本来の検査結果を判断しない。
- ES5 にない機能には対象版の根拠を付ける。BigInt と `&&` の組合せは、[論理演算の規則](https://262.ecma-international.org/16.0/#sec-binary-logical-operators-runtime-semantics-evaluation)がどのオペランドを返すかを決め、除算の規則がゼロの場合の例外を決める。

## 設計の確認に使う一例

`x && (42n / x)` を [M0 の規則](seed/Core.lean) で追う。入力がゼロなら `Eval.input` と `Eval.skip` だけで結果がゼロと決まる。非ゼロなら `Eval.proceed` で右辺へ進み、`Eval.quotient` が商を返す。ガードを外すと `Eval.zero` がゼロ入力の例外を導く。仮に別の規則から値も導けるなら `deterministic` の検査で止まる。Node で観測する 11 入力はこの証明の仮定に使っていない。

## 逐語移植をどこまで試したか

[ShortCircuit.lean](seed/ShortCircuit.lean) は [JSCert の 5 規則](https://github.com/jscert/jscert/blob/891828c11308350836cdb8e832e4d00ed3019d9c/coq/JsPrettyRules.v#L1455-L1477)に対応する中間段階を残す。原典の [ライセンス](seed/LICENSE-JSCert) を添付した。

| JSCert | Lean の `Red` | 確認する内容 |
| --- | --- | --- |
| `red_expr_binary_op_lazy` | `start` | [演算子の分類](https://github.com/jscert/jscert/blob/891828c11308350836cdb8e832e4d00ed3019d9c/coq/JsCommon.v#L1156-L1158) と左辺の評価 |
| `red_expr_lazy_op_1` | `convert` | 左辺が返した状態から値を真偽値に変換 |
| `red_expr_lazy_op_2_first` | `first` | 停止条件に合えば左辺の元の値を返す |
| `red_expr_lazy_op_2_second` | `second` | 右辺を左辺評価後の状態で読む |
| `red_expr_lazy_op_2_second_1` | `finish` | 右辺の値と状態を返す |
| [共通の中断規則](https://github.com/jscert/jscert/blob/891828c11308350836cdb8e832e4d00ed3019d9c/coq/JsPrettyRules.v#L743-L747) | `leftThrow` と `rightThrow` | 評価の途中で発生した throw とその時点の状態を保存 |

[JSRef の分岐](https://github.com/jscert/jscert/blob/891828c11308350836cdb8e832e4d00ed3019d9c/coq/JsInterpreter.v#L1887-L1900)に対応する `ShortCircuit.run` は直接計算する。左辺と右辺を読む関係と計算が一致するという仮定のもとで、`run_iff` がすべての状態、式、結果について `Red ↔ run = some 結果` を示す。`&&` と `||` の両方が対象。値の参照解決と実行コンテキストは引数にまとめ、真偽値変換は状態を変えない全域関数とした。発散や任意の制御完了はこの定理に含めない。

[Bridge.and_iff](seed/Bridge.lean) は状態を `Unit`、値を整数、例外を 1 種類とした場合に前提を M0 の定理で充足させる。任意の左右の式と結果で `&&` の二つの関係が一致する。BigInt は現代の仕様への拡張である。追加の 10 観測は状態を読み取り順の文字列に替え、両演算子の戻り値、例外、読み取り順を Node と比較する。

**移植の判断。** ES5 の研究や対照実験には原典の規則名と中間構文を残す価値がある。新しいプロジェクトには節ごとにこうした対応表と接続定理を残す方式を採る。古いビルド環境、パーサーの公理、数値の未定義部分まで前提にした一括移植は避ける。ここで機械検査したのは Lean に記述した関係同士である。Coq から Lean への翻訳の正しさは人手で確認した範囲にとどまる。
