# Prove the emitted JavaScript with javascript-lean

[日本語](#日本語)

This optional check uses the independent `javascript-lean` M1 checker. It runs on one
`.mts` module and an independent `js-lean.contract/1` file. The Rust verifier and its
ordinary CI jobs have no dependency on a sibling checkout.

From the repository root, build the compiler and set up the
[TypeScript 7 reference binary](../../docs/setup.md). Use Node.js 25, a trusted M1
checkout with its pinned Lean and Cargo dependencies, and a fresh output path.

```sh
cargo build --locked --release -j 2 -p tsc-rs-cli
export JS_PROOF="$PWD/../javascript-lean/js-proof"
p=proofs/interop
node "$p/javascript-lean.mjs" verify "$p/share.mts" "$p/share.spec.json" target/share-proof
node "$p/javascript-lean.mjs" replay "$p/share.mts" "$p/share.spec.json" target/share-proof
node "$p/check.mjs"
```

The driver copies the inputs into an isolated directory. The TS input must be UTF-8
without NUL bytes. To keep diagnostics meaningful the driver rejects the strings
`@ts-nocheck`, `@ts-ignore` and `@ts-expect-error` anywhere, including in literals.
Both compilers run with
strict checking, ESNext module output, `--noResolve` and empty type roots.
Diagnostics, a failed compiler or different emitted bytes stop the check.
The driver passes the unchanged `.mjs` bytes to `js-proof` and checks the resulting
bundle again in a separate invocation using the current source and contract.
It never imports or executes the supplied JavaScript.

- Exit 0 requires all declared contracts to hold. Exit 1 requires a checked
  counterexample. Both produce a manifest and a replayable JS bundle.
- Exit 2 covers unsupported inputs, mismatches and tool failures. Discard
  any incomplete output directory. Use a new destination for each verification.
- Replay recompiles the current TS input and checks the source, spec, compiler
  binaries, flags, emitted module and proof evidence. Rebuild the receipt after
  changing compilers or platforms. The manifest records the provenance and both reports.
  Keep the generated JSON unchanged. Run times and resource measurements are informational.
  The proof directory contains a copy of the emitted JS and the specification.
  Keep sensitive inputs private. The manifest is a local record with no signature.

[The example](share.mts) returns `0n` at zero without evaluating the division.
[Its contract](share.spec.json) covers every BigInt for `share` and requires a
nonzero argument for the private helper `unit`. [The test](check.mjs) removes the
guard without changing the contract. Type checking still succeeds. The kernel
checks the `RangeError` counterexample at `0n`.

The theorem concerns the emitted bytes under M1's `pure-bigint-v1` semantics
with the stated argument kinds and arity. Compiler agreement is an empirical
check. Equivalence between arbitrary TS and JS, runtime callers respecting
annotations, and conformance of a particular engine require separate evidence.

## 日本語

この連携は任意です。上のコマンドをリポジトリ直下で実行します。
`JS_PROOF` は信頼する M1 版の実行ファイルへの絶対パスで、標準の `ts-verify` からは起動しません。
[参照コンパイラの準備](../../docs/setup.md) と Node.js 25、M1 が指定する Lean と Rust が必要です。

TS は NUL バイトを含まない UTF-8 に限定します。診断を抑える `@ts-nocheck`、`@ts-ignore`、
`@ts-expect-error` は、文字列中や大文字小文字が異なる場合も保守的に拒否します。

[入力例](share.mts) では、非公開の `unit` はゼロ以外の BigInt、公開する `share` はすべての BigInt を
[仕様](share.spec.json) の対象にします。両コンパイラで型検査し、生成した JS がバイト単位で
一致したときだけ、その出力を Lean で検証して証明書を再検査します。入力の JS は実行しません。
[回帰テスト](check.mjs) では短絡評価を外しても型検査が通り、`0n` での `RangeError` を反証として確認できます。

全件成立は終了コード 0、検証済みの反例は 1、対象外・不一致・ツール失敗は 2 です。
`verify` には毎回新しい出力先を指定してください。失敗時は作成途中のディレクトリを破棄します。
`replay` は現在の `.mts` を再コンパイルし、原文、仕様、コンパイラ本体、オプション、出力 JS と証明結果を照合します。
コンパイラや実行環境を変更したら再度 `verify` を実行します。検証記録の JSON は生成時の形式のまま保存してください。所要時間などの測定値は参考情報です。保存先には JS と仕様の原文が含まれます。
`manifest.json` はローカルの検証記録で、署名はありません。

証明の範囲は M1 の `pure-bigint-v1` 実行規則と、仕様にある型・個数の引数です。
両コンパイラの出力一致はこの入力での観測です。TS から JS への変換の一般的な正しさ、
実行時の呼び出し側が型を守ること、特定の JS エンジンとの等価性は別の検証が必要です。
