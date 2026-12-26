# 検証ハーネスと KPI

`ts-verify --harness` は登録したファイルを同じ手順で検査し、結果と処理時間を記録します。個別の証明が成立しても、そのファイルに出現する構文の全用法を扱えるとは限りません。構文の出現、型検査、証明、実行例の照合を別々に集計します。

## 実行

リポジトリ直下で実行します。実装は Rust と Lean です。任意のユーザーファイルの検証方法は [検証器の使い方](../README.ja.md) を参照してください。

```sh
cargo build --locked --release -j 2 -p tsc-rs-cli -p tsc-rs-verify
export RUST_TEST_THREADS=1 LEAN_NUM_THREADS=1
target/release/ts-verify --harness --syntax
target/release/ts-verify --harness --type-level --jobs 1 --json > target/verify-types.json
target/release/ts-verify --harness --pure --jobs 1 --json > target/verify-pure.json
target/release/ts-verify --harness --pure-text --jobs 1 --json > target/verify-pure-text.json
target/release/ts-verify --harness --types --json > target/verify-types.json
target/release/ts-verify --harness --case valid --case invalid --case state/errors
target/release/ts-verify --harness --jobs 1 --json > target/verify-run.json
target/release/ts-verify --harness --node --json > target/verify-node.json
target/release/ts-verify --harness --node --case for-await --strict --json > target/verify-iterator.json
```

| コマンド | 使うもの | 合格の条件 |
| --- | --- | --- |
| `--harness --syntax` | Rust のパーサーとスキャナー | 登録した各ソースで構文・JSDoc の診断がない |
| `--harness --types` | 上記と `target/release/tsc-rs`、`target/typescript7/bin/tsc` | TS の例は両方で厳格に型検査し、非厳格な JS は構文のみを検査する。構文専用の例は除く |
| `--harness` | 上記と [指定版の Lean](../lean-toolchain) | 仕様数、証明、反例、未対応の診断が登録値に一致する |
| `--harness --node` | Node、Lean、対象によって Rust コンパイラー | [差分テスト](../differential/) の件数が一致し、未登録の差がない |
| `--harness --node --strict` | 同上 | 既知の差も 0 件。エンジンに差が残る環境では終了コード 1 |
| `--check` | 型検査と証明の環境 | 同じファイル群に加え公理監査、型の予測行列、浮動小数点演算、実装間の比較に合格する |

`--case` は複数回指定できます。名前は [登録表](../../crates/verify/src/harness/catalog.rs) と JSON の `cases[].case` で確認できます。利用者のファイル名や式は Node に渡しません。通常の証明では JavaScript を実行しません。差分テストはリポジトリにある固定のコードを実行するため、信頼できるチェックアウトでのみ実行してください。

[`--harness --type-level`](../Types.ja.md) は出力 JS を使わない仕様だけを選択します。`--types` は両コンパイラでの検査までで停止するため、証明の件数には加えません。変性注釈の違反が TS2636 で報告された場合は `variance-rejected` として区別します。型エイリアスの `type_instances` は、反復を除いた各仕様の型引数の組み合わせ数です。集計値はハーネスの `coverage.type_instances`、バッチの `type_instances` にあります。ジェネリック関数の全称証明と変性の証明には有限の組み合わせ数を付けません。

ジェネリック関数には、許された入力が 1 つでも存在するかを示す `generic_inputs` が宣言順に付きます。集計値の `generic_domains` はこの判定を証明した関数の数、`empty_generic_domains` はそのうち入力が存在しない関数の数です。ハーネスでは `coverage` の中、バッチではトップレベルにあります。入力がない場合も全称命題は成立するため `proved` に含みます。[入力の境界例](../generics/emptyDomain.ts)での検証手順は[型レベルのガイド](../Types.ja.md)を参照してください。

[型ガードとアサーション関数](../Types.ja.md) の `predicate_inputs` は入力の存在、アサーション関数とその補助関数の `normal_returns` は正常に戻る入力の存在を宣言順に示します。入力を検査した関数の数は `predicate_domains`、入力が空の関数の数は `empty_predicate_domains` です。正常復帰を検査した関数の数は `normal_return_checks`、そのうち正常に戻る入力がない関数の数は `no_normal_returns` です。最後の数には入力が空の場合も含みます。集計はハーネスでは `coverage` の中、バッチでは最上位です。

`--harness --pure` は外部状態に依存しないことを証明するケースを選びます。`coverage.evidence` の `pure-js` は、外部へのアクセスがないことを証明したケース数です。仕様に反例のある純粋関数も含むため、仕様の判定は `proved`、`refuted`、`unknown` を確認してください。

`--harness --pure-text` は型条件を満たす文字列に対する `.length` や、[範囲を検査してから先頭を読む例](../pureText/first.ts) を選びます。証拠の名前は `pure-text-js` です。[長さの例](../pureText/length.ts)は仕様を満たしますが、空文字列では `+0` と `-0` の両方が許されるため、一意性の集計では `ambiguous` です。

[添字の差分テスト](../differential/pure-index.mjs) は `--harness --node --case pure-index` で実行します。継承した getter の呼び出し回数、受信側の値、例外を比較します。

非厳格な `with` の `.js` は `--types` で `script-parsed` と記録します。所要時間も `rust_script_parse` と `reference_script_parse` に分け、型検査の時間から除きます。

通常の証明には [実行規則のガイド](../Operations.ja.md) の条件が適用されます。Node の版は `cohort.node` です。たとえば [for await...of](../differential/for-await.md) は Node v25.2.1 で 53 件中 49 件の完全一致と 4 件の差がありました。`cases[].node_differences` で両方の観測を確認できます。既知の差が修正されれば一致件数が増え、新たな差や異なる観測は通常モードでも失敗します。[スプレッドの getter の順序](../differential/spread-order.md) は同じ Node で 9 件中 5 件の一致と 4 件の差がありました。いずれも最終値のほかに呼び出しの順序や例外を照合します。

[配列を検索して早期終了する場合](../differential/async-array-find.md) は同期イテレーターの `return` を読む際の例外を含み、同じ Node で 528 件中 504 件一致、24 件が異なります。[Unicode 正規表現の語境界と先読み](../differential/regexp-boundary.md) は 48 件中 32 件一致、16 件が異なります。再現には `--harness --node --case async-array-find --case regexp-boundary --json` を使います。差分が 1 件でもあれば失敗させるには `--strict` を付けます。

## 任意の入力を一括検証する

```sh
target/release/ts-verify --batch --jobs 1 --json proofs/valid.ts proofs/invalid.ts proofs/state/counter.ts
target/release/ts-verify --batch --type-level --jobs 1 --json proofs/types/conditional.ts proofs/variance/valid.ts
target/release/ts-verify --batch --json proofs/jsx/render.tsx proofs/objects/enumSpec.ts proofs/rawTemplate.ts
target/release/ts-verify --batch --project --require-ecma --require-unique --require-total-spec --json proofs/project/main.ts
```

`.tsx` には JSX 用の読み取り規則を適用します。`--project` と追加条件 `--require-ecma`、`--require-unique`、`--require-total-spec` は `.ts` 用です。未対応の組み合わせは未判定として報告します。

`--batch` は利用者のファイルに対し、[明示された仕様とオプションの条件](../Operations.ja.md) がすべて成立したときだけ成功します。1 つ目は意図的に反例を含めているので終了コードは 1 です。

単独のファイルで `reduce` や `find` などを使う契約には、関数とコールバックの構文を調べて配列専用の判定器を優先します。ファイル名は判定に使いません。追加の保証を要求するときは、その保証を検査できる経路を維持します。各入力に使った経路は `results[].kind` に記録します。

- `files` は入力単位、`claims` は契約単位です。どちらも `proved`、`refuted`、`unknown` の合計が `total` です。一部の契約が判定できなければ、その入力を未判定とします。
- `results` は引数順です。契約を列挙できない入力は `expected_claims` が `null` で、`unclassified_files` に数えます。契約を列挙した後にコンパイルや証明に失敗すると、証拠のない契約を `unknown` に加えます。
- `uniqueness` と `totality` は指定時に実際に検査した契約についての内訳です。契約そのものが反証された入力では、この追加検査を省略して `null` にします。
- `performance.elapsed_us` は準備込みの経過時間です。`read_us` は入力の取得と検証方法の選択、`cold_build_us` は共通の Lean モジュール構築、`batch_us` はワーカー準備と検証全体の実時間です。`verification` の分位点と `batch_files_per_minute` の分子には、検証方法を選べた入力を使います。

各ファイルの単体検査と出力時は `--strict --target esnext --module esnext` を使用します。これにより `using` などに必要な標準ライブラリの型も検査します。反例探索で使うリテラル表は候補です。最終証明では Lean が元の全文から宣言、文字列、数値、呼び出し関係を照合し、探索結果に依存せず検査します。

## 品質指標

| 指標 | 目標と見方 |
| --- | --- |
| 誤って成功した既知の負例、消えた検証対象、証明不能のままの登録済み仕様 | 各 0 件。コンパイル失敗や証明の探索失敗を反例に代用しません |
| `coverage.expected_claims`、`coverage.claims`、`coverage.unaccounted` | 登録された明示仕様数、集計できた仕様数、集計から漏れた仕様数です。既定の検証モードで最後の値と `unknown` がともに 0 件であることを要求します |
| `coverage.proved` と `coverage.refuted` | 正しさを示せた仕様数と、違反する入力を検査した仕様数です。プロジェクト内の同一モジュールは入口ごとに数えます |
| `coverage.quality_checked` | 一意性と全域性を検査した仕様数です。これを分母に `unique` と `total` を確認します。固定の動作を証明したケースは `coverage.cases.operational` で別に数えます |
| `coverage.ambiguous` と `coverage.partial` | 許容する結果が複数ある仕様数と、ある候補で真偽値を返さない仕様数です。[ambiguousPartial.ts](../ambiguousPartial.ts) のように同じ仕様が両方に入ることがあります |
| `coverage.cases.unsupported` | 型検査を通った後、純粋関数向けの変換器が指定の理由で拒否したケース数です。別の検証モードで扱える場合があります |
| `coverage.node_matches`、`node_differences`、`node_unsupported`、`node_syntax_rejections` | 有限の実行例のうち完全一致、既知の差、モデルの対象外、両側が構文エラーとした件数です。証明数には加えません |
| `syntax.groups` | 構文の分類別に AST、字句を含む総数、仕様を証明したケース・反例を得たケース・固定の動作を証明したケースに出現した AST の種類数を示します。重複があります |
| `syntax.outside_positive_cases` | AST で観測し、明示仕様がすべて成立したケースにも固定の動作が証明されたケースにも出なかった種類です。検証モードの結果から次の実装対象を選ぶのに使います |
| `syntax.kinds` | `SyntaxKind.Count` 未満の全列挙子について、到達可能な AST または独立の字句走査で出現したケース数を記録します。空の `files` は今回未観測です |

`syntax/` の例は構文専用です。型エラーや外部参照を許すので実行しません。[contracts/](contracts/) には、純粋関数用の変換器が拒否しても専用の実行規則で扱える例があります。対応する契約を証明できた数と、ユーザー定義の仕様を持たない関数に対する固定の動作保証を分けます。純粋関数用の診断も単体テストに残しています。`scanner_only` は字句だけで観測した種類です。コメントと空白を含む走査を行い、先頭のシバンは `get_shebang`、JSX 内の空白はパーサーが記録した字句の分類で確認します。汎用スキャナーは正規表現、テンプレート、JSX などでパーサーと異なる区切り方をするため、`ast` と `scanner` を分けています。コメント等のトリビア、回復用・変換用ノードも一覧から除外しません。

## 性能指標と比較方法

同じマシン、電源設定、ビルド、スレッド数、入力群で比較します。ほかの重いビルドを止めた状態で、基準と候補を交互に測ってばらつきを確認してください。日常の短い比較には同じ `--case` を選びます。全件計測時は絞り込みを省きます。

```sh
export RUST_TEST_THREADS=1 LEAN_NUM_THREADS=1
target/release/ts-verify --harness --case valid --case invalid --case state/counter \
    --case objects/transfer --repeat 5 --json > target/verify-base.json
target/release/ts-verify --harness --case valid --case invalid --case state/counter \
    --case objects/transfer --repeat 5 --baseline target/verify-base.json --json > target/verify-next.json
```

- `--jobs N` で同時に処理するケース数を指定します。既定は 1 で、2 以上では専用の作業ディレクトリを分け、今回構築した Lean モジュールを再利用します。JSON の順番は登録順のままです。各 Lean プロセスは `-j1` で動きます。`cohort.lean_threads` はこの実効値を記録します。Rust のテストも順番に実行するには `RUST_TEST_THREADS=1` を指定してください。
- 検証で共有する Lean モジュールは、コンパイルを始める前に必要なソースを揃えます。実行中のベンチマークと並行してコードを変更する場合、比較用の測定は同一リビジョンを別ディレクトリに固定して行います。
- `performance.cold_build_us` は空の一時ディレクトリで Lean モジュールを構築する時間です。OS のファイルキャッシュは消しません。
- `performance.elapsed` は各ケースで入力読込を始めてから検査完了までの時間です。既定モードは証明対象のケースだけを集計します。プロジェクトは 1 ケースです。型検査と証明の内訳は `rust_typecheck`、`reference_typecheck`、`verify` にあります。最後の項目には出力 JS の生成、探索、証明検査が含まれます。
- 時間はマイクロ秒です。p50・p95・p99 は昇順で切り上げ順位を取ります。処理件数は計測対象の件数をその時間の合計で割った毎分の値です。`batch_us` は構文専用の例なども含むバッチ全体の実時間です。`batch_cases_per_minute` はバッチ内の全ケース数を実時間で割った毎分の値です。並列時の処理件数の比較にはこちらを使用します。`--repeat` は各回で再検証し、品質指標の重複を防ぎます。入力や判定・反例が変わったケースは `changed_inputs` と `changed_results` で報告して失敗にします。
- `performance.lean.search` は反例候補などを探す Lean の処理時間、`performance.lean.proof` は証明書を検査する処理時間です。子プロセスの起動、インポート、再試行を含めてファイルごとに合計し、その段階を実行したケースの分布を出します。`search_calls` と `proof_calls` はそれぞれの起動回数です。初回のモジュール構築と Node 経由の Lean 実行は含みません。各ファイルの内訳は `cases[].lean`、`--batch` では `results[].lean` です。
- `performance.slowest_cases` は p95 が大きい順に最大 8 件を表示します。`at_p95` はその順位の反復の実測値で、型検査・探索・証明の内訳を同じ反復から採ります。`--batch` の `performance.slowest_files` は `verify_us` の降順です。
- `--baseline` では `comparison.metrics` に基準値と候補値の変化を記録します。`slower`、`faster` は p50 の差が大きい順に各 8 件までです。ケース名と反復番号の組で判定や証拠の種類を照合し、欠落や差異があれば失敗にします。`changed_outcomes` は判定などの変化を、`changed_notes` は診断文の変化を示します。基準との診断文だけの差は調査用です。
- `performance.checked_claims_per_minute` は証明または反証できた仕様数をバッチの実時間で割り、毎分に換算します。`cold_checked_claims_per_minute` の分母にはモジュール構築も含みます。`--batch` では後者に最初のファイル解析も含めます。速度の分子には繰り返し実施した検査を含め、品質の件数は初回だけを数えます。検証した仕様がない場合は `null` です。
- `performance.memory` は OS の `getrusage` が返す実行プロセス自身と終了済み子プロセスの最大常駐メモリをバイトで示します。プロセス群の同時使用量の合計は計測しません。取得できない値は `null` です。
- 基準から **p95、初回ビルド時間、子プロセスの最大常駐メモリが 15% 以上増加**、または **毎分の処理件数が 10% 以上低下** したら要調査とし、`--baseline` では終了コードを非ゼロにします。比率は初期の運用目標であり、絶対的な速度保証はありません。
- 比較には成功した JSON を使います。入力の指紋、実行段階、反復回数、同時実行数、OS・CPU 構成、デバッグ設定、Lean の指定などが異なる基準は受け付けません。入力の指紋は測定対象を識別するためのもので、証明書の照合には元のテキストを使用します。

### 全体計測の読み方

macOS arm64 の固定版 477 ケースを release ビルド、`LEAN_NUM_THREADS=2`、`--jobs 2`、各 1 回で調べた例では、明示仕様 856 件のうち 610 件を証明し、246 件の違反を確認しました。未判定と集計漏れは各 0 件です。品質も検査した 405 件のうち 362 件は結果が一意で、396 件は全域でした。構文専用の 10 ケース、実行規則を検査した 21 ケースは仕様数に加えません。

同時に他の試験を走らせたこの例では初回構築 117.83 秒、バッチ 980.81 秒、毎分 52.37 仕様、構築込みで毎分 46.75 仕様、1 ケースの p95 は 10.52 秒、子プロセスの最大常駐メモリは 2,013,626,368 バイトでした。負荷や対象集合の違う測定値は回帰判定の基準に使えません。性能変更の比較では同じファイル、同じ実行条件で基準を取り直します。

### 初回の計測例

macOS arm64、release ビルド、`LEAN_NUM_THREADS=2`、1 並列で、`valid`、`invalid`、`runtime/quality`、`state/counter`、`state/errors`、`objects/transfer`、`objects/aliasBug`、`project/main`、`project/broken` を各 3 回測りました。両方で仕様 17 件を証明し、反例 7 件を確認しました。各列の初回ビルドは 1 回だけの測定です。実行中のマシン負荷にも依存するため、手元の環境で基準を取り直してください。

| 指標 | Lean モジュールを個別に構築 | ハーネス用にまとめて構築 |
| --- | ---: | ---: |
| 初回ビルド | 91.97 秒 | 17.34 秒 |
| 1 ケースの p50 | 1.51 秒 | 1.33 秒 |
| 1 ケースの p95 | 4.71 秒 | 4.20 秒 |
| 処理件数 | 27.23 件/分 | 30.58 件/分 |
| 子プロセスの最大常駐メモリ | 1,363,722,240 バイト | 1,350,451,200 バイト |

`--json` は結果を標準出力、進捗と失敗理由を標準エラーに出します。準備や基準の読み込みに失敗すると、終了コード 2、`ok: false` と `error` を出力します。成功とみなすには終了コード 0 と `ok: true` を確認してください。登録済みの反例や拒否を再現した場合もハーネスのテストとしては合格です。個別のプログラムについては必ず `cases[].outcome` と `evidence` を確認してください。
