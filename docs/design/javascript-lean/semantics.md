# 証明対象と信頼の境界

[設計の入口](README.md) · [JSCert との対応](jscert.md) · [検証データの例](harness.md)

## M1 で検証する言語

ファイルは UTF-8 の厳格な ES モジュール一つ。初版では構文を ASCII の明示的な文法に制限し、全バイトを消費する。セミコロンを必須とし、コメント、改行による `return` の終了、識別子のエスケープ、暗黙のセミコロン挿入を必要とする入力は拒否する。対応外を JS の構文エラーと報告しない。

| 対象 | 初版で許すもの | 受け付けない例と理由 |
| --- | --- | --- |
| 宣言 | 名前付き関数、任意の `export`、単純な仮引数、関数本体の先頭の局所 `const`、末尾の `return` | import、同名の宣言、初期化前の参照、暗黙の大域参照はスコープ検査を通さない |
| 式 | BigInt の十進リテラル、真偽値、局所名、括弧、BigInt 専用の単項 `-` と `+ - * /`、`===`、`&&`、`\|\|`、条件演算子、内部関数の直接呼出し | 自動変換が必要な混合算術、動的な呼出し、`eval`、暗黙のユーザーコード実行 |
| 純粋性 | 全分岐、全引数、非公開関数を含む全本体を検査。閉じた非循環の呼出しグラフ | 外部値、プロパティ、可変セル、時刻、乱数、入出力、未知の組込み、再帰は初版の範囲外 |
| 仕様 | 宣言ごとの引数領域、全域な前提、結果・例外に対する全域な述語。引数の個数も契約に含める | 仕様欠落、余分な仕様、未定義演算、常に偽で空の入力領域、実装を呼び戻す仕様は成功させない |

字句解析では最長一致を使い、`x--1n` と `x - -1n` を区別する。`01n`、重複仮引数、厳格モードで禁止される `eval` や `arguments` の束縛を拒否する。`&&` と `||` は選択したオペランド、`===` は真偽値を返す。

条件式、短絡、呼出しの評価順序は意味規則に含める。内部呼出しでは実引数を左から右へ評価し、途中の例外で残りを打ち切る。初版の全入力保証は指定した個数・型の呼出しに限る。仮引数の不足・余りを解釈する版に進むときは、余分な引数の評価も定義する。[EvaluateCall](https://262.ecma-international.org/16.0/#sec-evaluatecall) と [FunctionDeclarationInstantiation](https://262.ecma-international.org/16.0/#sec-functiondeclarationinstantiation) が参照点になる。

## カーネルで検査する主張

以下は目標の記法。実装済みの小さな版は [Core.lean](seed/Core.lean)。M1 の `Step P H s t` はプログラム `P` とホスト `H` を固定した 1 ステップの関係。状態には環境、評価中の式、次に行う処理を記録したスタック、外部状態、アクセス履歴を含める。`Exec` は初期状態から有限回の `Step` により終状態へ到達すること。ホストは外部アクセスを受けると任意の応答を返せる。

```text
tick_spec      Step P H s t ↔ tick P H s = next t
sound          run P H n s = done o → Exec P H s o
complete       Exec P H s o → ∃ k, ∀ n ≥ k, run P H n s = done o
deterministic  Exec P H s a → Exec P H s b → a = b
isolation      Pure P → f ∈ P → Reachable P H (start f args world) s →
                 s.world = world ∧ s.events = []
independence   Pure P → 同一入力で任意の二つのホストから観測される完了が一致
```

- `run` の予算切れ、未対応、内部不整合は完了に含めない。言語上の例外は完了の一種。有限導出を再現できても、全入力での停止は別途必要になる。
- 純粋性は読み取りも禁止する。最終状態が同じでも、読み取った外部値に応じて結果が変わる場合がある。途中で書き戻した場合も検出できるよう、全到達状態を対象とする。
- 最初の停止証明は式サイズと非循環な呼出し順位による。整礎再帰を導入したら入力ごとのランク減少を要求する。`∀ x, ∃ k` と `∃ k, ∀ x` を別々に報告する。実機のスタック、メモリ、制限時間はこの定理の射程外。
- 効果のある処理へ拡張したときの決定性は、ホストの応答列とスケジュールも固定して述べる。ホスト仕様が許す複数の結果を一意の値へ押し込めない。

## ファイル全体の正しさ

```text
Bound(src, specs, P) :=
  parseAll(src) = ok P ∧ wellScoped(P) ∧ declarations(P) ≠ []
  ∧ validSyntaxTypesAndTotality(specs)
  ∧ declarations(P) と keys(specs) が重複なく一対一に対応

Valid(f) :=
  (∃ args, Pre_f(args))
  ∧ ∀ args, Pre_f(args) →
    ∃ c, Post_f(args, c) ∧ ∀ H world,
      Exec P H (start f args world) (c, world, [])

CallsRespect(P, specs) :=
  ∀ f ∈ P, ∀ args H world, Pre_f(args) →
    ∀ (g, vs) ∈ reachedCalls(P, H, start f args world), Pre_g(vs)

Verified(src, specs) :=
  ∃ P, Bound(src, specs, P) ∧ Pure(P) ∧ CallsRespect(P, specs) ∧ ∀ f ∈ P, Valid(f)
```

`start` は空のアクセス履歴から始まる。`c` は戻り値か例外で、外部状態を含まない。`reachedCalls` は全実行接頭辞で実引数の評価を終え、関数へ入る時点の集合。`1n / x` を返す補助関数の前提が `x ≠ 0n` なら、呼出側が例外を許しても `helper(0n)` を拒否する。

正常終了を要求する仕様では `Post` がすべての例外を拒否する。例外を明示的に許す仕様では種類も検査する。反証には、前提を満たす具体入力、実行導出、事後条件の否定、決定性を要求する。停止の探索失敗だけから反証を作らない。前提が空、内部呼出しの引数条件が未証明、仕様が一部の入力しか解釈できない場合は、該当箇所を示して未判定とする。

仕様が一意の結果を定めるかは追加の性質。例えば M2 の Number で `result === 0` は [IsStrictlyEqual](https://262.ecma-international.org/16.0/#sec-isstrictlyequal) により二つの符号のゼロを許す。値の観測を [SameValue](https://262.ecma-international.org/16.0/#sec-samevalue) とする契約では区別する。実行が決定的でも仕様が曖昧な場合がある。

## どこを信頼するか

| 対象 | 証拠と残る前提 |
| --- | --- |
| Lean | 固定版のカーネル、基礎定義、列挙した許可公理。目標の型と依存公理を検査。規格の英語を意図通りにモデル化したかには人のレビューが必要 |
| JS 原文 | M0 は手書き AST。M1 は Lean 自身が読んだ原文の全文・構文木・仕様との対応。規格の構文全体との同値は別の課題 |
| Rust、探索器、キャッシュ | 候補・ヒント・ソースを供給できる。最終判定には原文と仕様から Lean で再検査した定理を使う。キャッシュキーやハッシュ一致だけで合格させない |
| TS と JS の橋渡し | 出力された特定の JS に対する契約。TS と同じ動作と主張するには別に変換保存の定理が必要。型情報は入力条件の候補であり、JS 呼出側の適合性は別途検査 |
| Node、Test262 | 独立した有限の観測。差分をモデルやエンジンの調査に使い、証明の前提には加えない |

## 拡張時の不変条件

値の識別、参照の同一性、評価順序、例外前の状態を保存する埋め込みを先に定義する。新しい機械が旧部分言語に対して同じ観測を返す定理を、受け入れ範囲の拡大と同じ変更に含める。文字列は UTF-16 コード単位列で扱う。文字列の範囲外添字はプロトタイプ上の getter を呼べるため、純粋性を主張するには範囲内の証明が必要になる。[String Exotic Objects](https://262.ecma-international.org/16.0/#sec-string-exotic-objects) を参照。
