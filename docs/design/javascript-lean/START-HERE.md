# 次のセッションで始める

**最初の課題は、手で書いた Lean の構文木と実際の JS 原文の間を埋めること。** [全体設計](README.md) と [JSCert との対応](jscert.md) を読んでから、次の開始文を使える。

> このフォルダーを出発点に、JavaScript の動作を Lean 4 で証明する独立プロジェクトを実装してください。まず M0 を再現し、M1 の最初の課題として examples/guarded.mjs を全文読み取って、仕様ファイルと全関数の対応を Lean で検査してください。次に 2 関数の全入力証明と 1 関数の反例、原文または仕様を変更した証明書の拒否まで通してください。実行比較と証明を分け、KPI と CI を更新してください。Lean は -j1、テストは直列でお願いします。

## 開始状態

- このディレクトリだけを空の作業先へ展開する。依存する `tsc-rs` ワークスペースや Python はない。独立リポジトリの公開先と名前は未設定。
- [M0](seed/Core.lean) は Lean で表した BigInt の式が対象。[短絡の規則](seed/ShortCircuit.lean)は JSCert の 5 規則と例外伝播をもとにしたもの。[接続定理](seed/Bridge.lean)は `&&` に対応。Coq からの自動変換や原文の同値証明は未実施。
- 検査した版は Lean 4.37.1 と Node.js 25.2.1。下のコマンドを展開先のルートから実行する。期待値はテスト 5 件、監査対象 8 定理、契約 2 件のうち 1 件成立と 1 件反証、有限の比較 35 件一致、依存公理は `propext` のみ。
- [CI のひな形](workflow.yml.example)はローカルで構文と合否条件を確認した。ホスト上の実行は未確認。新プロジェクトの CI の有効化は独立した作業になる。

```sh
node --test seed/measure.test.mjs
node seed/check.mjs > report.json
jq '{ok, theorems, claims, axioms, differential}' report.json
```

## M1 の最初の変更で確認すること

1. [原文](examples/guarded.mjs)をファイル名や既知の文字列に依存しない文法で読み取る。構文木を直接渡した場合と、原文から復元した場合の証拠を区別する。
2. [仕様](examples/guarded.spec.json)を独立に読み、非公開の `quotient` を含む 3 宣言と一対一に対応させる。期待する判定を書いた [case](examples/guarded.case.json) はテストだけが読む。
3. `quotient` は非ゼロ入力で、`guarded` は全 BigInt で成立する。後者から前者へ入るときの前提も証明する。`eager(0n)` は `RangeError` で反証する。
4. 空白 1 バイト、実装、仕様、関数数をそれぞれ変え、古い証明書が通らないことを確認する。対象外、証明予算切れ、例外を分ける。
5. [ハーネス](harness.md)、[KPI](kpi.md)、[CI](ci.md)の記録を更新する。規格由来の仮定と機械検査した定理を分ける。型情報の連携はこの後に扱う。
