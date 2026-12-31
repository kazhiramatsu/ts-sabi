# LSP の性能（2026-10-16〜）

利用者の指示（2026-10-16）：「主要プロジェクトでの差分を修正してください。その後、パフォーマンス改善に進んでください。LSP、
noEmit、d.ts、js emit でtsgoより速くなる、ピークメモリを少なくするのが目標です」。主要 project の LSP の差分（#822〜#824）の後、
言語 server の速さと memory を tsgo `aa8149273` に揃える。CLI の各 mode（noEmit・d.ts・JS emit）の README の計測は、
利用者がいる時に `nice` なしで行う（それまでの値は [ts71-perf-2026-10](../ts71-perf-2026-10/README.md)）。

## 計測の方法

- **session**：#822 の生成した session（`~/dev/real-projects.noindex/lsp-compare`。各 file を開き、診断・symbol・折り畳み・
  semantic token・整形、識別子 40 か所の hover・定義・型定義・highlight、その 1/10 の references、1/4 の completion と
  signature help）。tsgo と tsc-rs に同じ要求を送り、答えを突き合わせる。
- **道具**：`time-run.sh <label> <root> <glob>`（両 server を `/usr/bin/time -l` の下で、要求ごとの時間を `<name>.times` に）、
  `times.py <out>`（method ごとの合計と差の大きい要求）、`repeat.py`（一つの要求を繰り返す。`--touch` で先に他の file を
  開閉、`--crlf-to-lf`、`--log`、`--pid-file`/`--wait-file` で profiler を付ける）、`each.py`（各 file に一つの要求）。
  profile は macOS の `sample` と `target/claude-tools/sample_tree.py`（関数の下の重い枝の集計）、program の作成は
  `TSRS_PHASE_TRACE=1`。
- **負荷**：triage は `nice -n 20`（両 server とも同じ条件）。README に載せる計測は利用者と一緒に行う。
- **driver の本文**：driver は file を Python の `read_text` で読み、CRLF を LF に変えて送っていた。TypeScript-6.0 の checkout
  には CRLF の file があるので、開くたびに file が変わり、両 server が project を作り直していた。editor と同じく本文の byte
  のまま送るように直した（`read_bytes().decode("utf-8-sig")`）。それまでの比較は両 server に同じ入力を送っており有効。

## slice 1：references と program の読み込み（#825）

- **merge**：#825 → `0ea502d21`（hosted run 38881695652）。commit：7b3edf580（名前の表）、4cf22627a（projects をまたぐ検索）、
  048d99c39（program の読み込み）、24890b8b2（planner の clippy）。
- **名前の表は file ごとに一度**：tsgo は `SourceFile.GetNameTable` を file に持つ（`nameTableOnce`）。tsc-rs は大域の
  references のたびに、検索する program の全 file（library を含む）の表を所有の文字列の `BTreeMap` で作っていた。表を
  `SourceFile` の cell（`NameTableCell`）に置き、候補の位置は memmem（Go `strings.Index`）で探す。
- **projects をまたぐ検索を並列に**：tsgo `handleCrossProject` は project ごとの検索を work group に積む。queue の項目を
  波ごとに `WorkerBudget::automatic().map_ordered` で検索し、答え・元の位置・既定の定義は queue の順に取る（一つずつの
  loop と同じ答えと次の project）。
- **program の作成は parse cache から**：tsgo の compiler host は session の parse cache から file を取る。loader は parse の
  前に parse cache（`ProgramOptions` の `ParseCacheHandle`、project system の document registry。library の bundle も
  `lib_documents` に登録する）を引き、cache の木から import を計画して自分の parse を残さない（checker は前から cache の
  document を取っていた）。UTF-16 の位置は木の snapshot から（cache の木は index を作り済み）。
- **並列の読み込みと bind**：`FileSystem::permits_parallel_reads`（project system の `SourceFs` は true：読むのは snapshot の
  file、記録は集合）で VFS の compiler host が loader の先読みを許す。言語 server は自動の worker の予算で読み込み、
  live program は worker で bind する（tsgo の work group）。
- **snapshot の file system の cache**：tsgo の snapshot の file system は `cachedvfs`。各 snapshot の file system を
  `CachedFs`（metadata・有無・realpath・一覧を一度だけ問い合わせる）で包む。
- **計測**（`nice -n 20`。前は main と同じ code の build、ただし * の行は slice 1 の途中の build（名前の表と parse cache の後、
  並列化の前）。後はこの branch）：

  | 場面 | 前 | 後 | tsgo |
  |---|---:|---:|---:|
  | 大域の references の繰り返し（TypeScript compiler `tsbuild.ts:51:13`） | 636 ms | 0.9 ms | 0.9 ms |
  | 12 project にまたがる references（`declarations/diagnostics.ts:270:17`）* | 2.66 s | 1.65 s | 1.61 s |
  | 開き直しで 11 project を作り直す（CRLF→LF で強制） | 1.75 s | 0.35 s | 0.026 s |
  | hono：289 file を開いて診断 * | 17.05 s | 13.8 s | 4.31 s |

  session 全体（editor と同じ本文）：

  | project | 要求 | tsc-rs | tsgo | tsc-rs peak RSS | tsgo peak RSS | 違い |
  |---|---:|---:|---:|---:|---:|---:|
  | TypeScript compiler（`src/compiler`、12 project） | 36,739 | 44.8 s | 50.3 s | 1.69 GB | 3.28 GB | 0 |
  | hono（`src`） | 47,637 | 42.9 s | 23.4 s | 1.12 GB | 0.82 GB | 42 |

  hono の 42 件は tsgo 自身の揺れ：40 件は #822 で記録した timing middleware の import 先（tsc-rs `../..`、tsgo
  `../../middleware/timing`）、2 件は rest の型の property の順（以前の 5 回と tsgo だけの 2 回は tsc-rs と同じ順）。
- **test**：program `the_planner_reads_a_cached_parse_instead_of_parsing`、host
  `a_cached_file_system_answers_entries_as_it_first_did`。
- **検査（048d99c39）**：conformance 0 regressions、`--checkers 4` は既知の 4 件、suites 0 regressions（ratchet は変わらず、
  lsp 4,583/4,584、tsc 227/229。suites は 33 s、#824 の時は 249 s）、全 crate の test、API client sync 356/356・async
  365/365。24890b8b2 で clippy（`-D warnings`）、fmt、program の test。
- **残り**：project の作り直しはまだ tsgo の約 2 倍（hono の test の project 50〜80 ms 対 27〜55 ms、強制した 11 project の
  作り直し 0.35 s 対 0.026 s：cache の木の import の巡回、registry の本文の hash、直列の識別子と bind の予約）。

## slice 2：auto-import の completion（#826）

- **merge**：#826 → `f298be6af`（hosted run 38890844211）。commit：0489ce606（cache の計画）、0f5a3a7c8（alias resolver）、
  1b686b3ea（group の map）、8f6a08e91（clippy）。
- **alias resolver は解決した file だけを読む**：tsgo の `aliasResolver` は checker に entrypoint だけを渡し
  （`SourceFiles()`）、module を解決した時にその file を読んで bind する（`GetSourceFileForResolvedModule`）。tsc-rs は到達
  できる全 file の全要求を先に読んでいた（vitest の型から jsdom の JS が 1,054 file、vue の root の bucket を作るたびに
  494 ms。tsgo も open file の依存が変わるたびに作り直すが約 10 ms）。tsc-rs の checker は file を先に持つので、読んだ
  file で checker を作り、まだ読んでいない file に解決した要求は記録して（失敗した lookup にはしない）、その file を足した
  checker で抽出をやり直す。足りない file が無くなるまで繰り返す（`extract_from_resolved_files`）。読む file は tsgo と同じ。
- **alias resolver の parse と document**：session の parse cache から計画し（`plan_source_requests_cached`）、checker は
  session の document を共有する（`RegistryCloneHost::documents`）。前は二度 parse し、何も共有しなかった。
- **package の抽出を並列に**：tsgo は実 path ごとの package を work group で抽出し、その後 `@types` の代わりを抽出する。
  二つの波とも worker で行う（入力は `Sync`）。
- **completion の group は map で引く**：tsgo の group は map。tsc-rs は順序のため `Vec` に持ち、export ごとに線形に探して
  いた（候補の数の二乗。playwright-core の completion は毎回 172 ms、tsgo 39 ms）。鍵から位置を引く map を併せて持つ
  （順序は変わらない）。
- **編集の古い file**：`LiveProgram::reuse` は古い file の計画も parse cache から作る（前は編集のたびに parse し直していた）。
- **計測**（`nice -n 20`、editor と同じ本文）：

  | 場面 | 前（#825） | 後 | tsgo |
  |---|---:|---:|---:|
  | vue：package で最初の completion（`runtime-core/src/apiWatch.ts`） | 0.83 s | 0.16 s | 0.06 s |
  | vue：同じ completion の繰り返し（2.6 MB） | 51 ms | 22 ms | 27 ms |
  | playwright-core：completion の繰り返し（`client/frame.ts`、3.5 MB） | 172 ms | 41 ms | 39 ms |

  | project | 要求 | 前（#825） | 後 | tsgo | 違い |
  |---|---:|---:|---:|---:|---:|
  | vue（`packages/*/src`） | 41,256 | 23.3 s | 16.0 s | 12.2 s | 9 |
  | playwright-core（`src`） | 60,108 | 42.0 s | 33.8 s | 26.8 s | 50 |
  | effect（`packages/effect/src`） | 89,249 | 76.1 s | 60.1 s | 63.0 s | 69 |
  | hono（`src`） | 47,637 | 42.9 s | 40.0 s | 22.5 s | 45 |
  | zod（`packages/zod/src`） | 59,207 | 20.9 s | 20.3 s | 22.3 s | 0 |
  | TypeScript compiler（`src/compiler`） | 36,739 | 44.8 s | 43.7 s | 49.0 s | 0 |

  （vue・playwright-core・effect・zod の「前」は #825 の途中の build。）違いは #822 と #824 で記録した種類：vue の
  runtime-core の `version`/`TrackOpTypes` の import 先（ほか 4 件は tsgo だけの再実行 2 回で違う答えか tsc-rs と同じ答え）、
  playwright-core の codemirror の `lint`/`overlayMode` と `registry`、effect の `HttpApiSchema`/`Schema` の再 export、hono の
  middleware の import 先と hover。hono の tsc-rs の 45 件の答えは、#825 より前の今朝の記録と byte まで同じ（tsgo の答えは
  16 件で変わった）。比較の道具に `classify.py`（違う項目の名前でまとめる）を足した。
- **test**：lsp `auto_imports_follow_a_chain_of_re_exports`（`export *` 二段と `export { deepValue } from "dep"`：tsgo の
  候補。import だけの file は読まない）。これと #824 の `auto_imports_resolve_a_package_s_javascript_re_export` は、抽出を
  一つの checker で止めると落ちる。
- **検査（53d72e28a、origin/main 18a35e729 と merge 済み）**：conformance 0 regressions、`--checkers 4` は既知の 4 件、suites
  0 regressions（ratchet は変わらず、lsp 4,583/4,584、tsc 227/229）、全 crate の test（lsp 63）、API client sync 356/356・
  async 365/365。8f6a08e91 で clippy（`-D warnings`）、fmt、ls・lsp の test。
- **残り**：package の bucket の最初の作成はまだ tsgo の約 2.5 倍（vue の package で最初の completion 0.15 s 対 0.06 s）：
  読んだ file の要求を全部先に解決し（tsgo は checker が求めた時）、段ごとに checker を作り直す。

## slice 3：要求の thread・symbol の連鎖・build の file の lock（local のみ、未 push）

2026-10-16 の利用者の指示で差分の修正を先にすることになり、slice 3 は local の branch のまま Fable 5.1 に引き継いだ。
branch・commit・済んだ検査・残りは [ts71-real-projects](../ts71-real-projects/README.md) の「3. 性能の slice 3」。

## slice 4：tsrs に対する調整（2026-12-31〜2027-01-01、#1083）

利用者の指示（2026-12-31）：「あとまだやってなったのはlspです。こちらのパフォーマンスチューニングをお願いします」。
KPI の最初の測定（[run 52997424437](https://github.com/kazhiramatsu/tsc-rs/actions/runs/52997424437)）では、editor の 32 cell の
うち 29 が `tsrs` に負け、1 が勝ちだった。

- **merge**：#1083 → `51f4ac9f3`（hosted `ci` [53019221758](https://github.com/kazhiramatsu/tsc-rs/actions/runs/53019221758)、`compare` [53019221682](https://github.com/kazhiramatsu/tsc-rs/actions/runs/53019221682)、`kpi` [53019221684](https://github.com/kazhiramatsu/tsc-rs/actions/runs/53019221684)、判定 met）。#1074・#1075・#1076・#1082 の
  commit をそのまま含み、これらは閉じた。
- **計測の場所**：hosted Linux（Actions）だけ。workflow `kpi` の editor の部分（8 project、base・head・`tsrs`・base の再測を
  交互に 5 回、中央値）と、server の sample の内訳（`diag/lsp-account`）。以前の節の `target/claude-tools` の道具は使わない。
- **進め方**：server の全 sample を要求と関数に割り付けた表を 5 回作り、`tsrs` より高い行だけを直した。一 commit が一行。
- **主な行**（詳細と値は PR の本文）：
  - hover のたびに全 file の木を表示用の arena に写していた → node の file だけ。
  - workspace symbol は問い合わせのたびに全 file の宣言の表を作っていた → file に持つ（tsgo `GetDeclarationMap`）。
  - program 全体の lock を要求の間ずっと持っていた → checker ごとの lock。outline・folding は checker を待たない。
  - 編集した package を auto-import のために何度も parse・解決していた → 一度だけ。編集のない file の document は残す。
  - `package.json` を候補の export ごとに読んでいた → checker の host に持つ。
  - `declaration` の project で、診断のたびに全 file の宣言の path を計算していた → 必要な file だけ。
  - 編集のたびに全 file の hash を計算し、全 file の表を作り直していた → hash は text に持ち、表は前の program と共有。
  - 編集のたびに診断の checker を先に作っていた → 要求が取る時に作る。query の checker は最大 3（tsgo の pool の既定）。
  - editor の木を最終の identity に写していた → 最初からそこに parse する。
- **memory**：並列の要求の checker が program 全体の検査の大きさの表を予約し、Linux では空いた memory を 1 秒持っていた。表は
  小さく始め、server は 300 ms で返す（100 ms は最大 7 % 遅い。1 秒と 300 ms は同じ速さ）。
- **結果**（base → head、括弧は `tsrs` v7.1.0-beta.tsrs3）：

| project | 開く | 入力 | 1 打鍵の全要求 | 閲覧 | peak |
| --- | ---: | ---: | ---: | ---: | ---: |
| hono | 93.4 → 86.5 ms (72.2) | 16.4 → 6.7 ms (7.9) | 12.5 → 8.4 ms (8.5) | 1.0 → 0.6 ms (0.6) | 396 → 373 MiB (243) |
| zod | 137 → 127 ms (121) | 79.6 → 68.2 ms (87.6) | 77.3 → 51.0 ms (75.8) | 1.6 → 1.0 ms (1.2) | 1,186 → 901 MiB (611) |
| effect | 190 → 164 ms (149) | 61.8 → 29.3 ms (29.3) | 67.9 → 35.5 ms (34.7) | 3.0 → 1.7 ms (2.0) | 3,417 → 1,901 MiB (1,164) |
| typescript | 178 → 155 ms (174) | 77.4 → 51.0 ms (57.7) | 127 → 68.2 ms (77.2) | 5.5 → 2.7 ms (2.8) | 1,381 → 1,004 MiB (535) |
| next | 407 → 386 ms (323) | 1,794 → 207 ms (192) | 1,811 → 170 ms (155) | 1.8 → 1.1 ms (1.1) | 890 → 878 MiB (809) |
| vscode | 1,138 → 1,023 ms (853) | 212 → 26.5 ms (37.8) | 90.1 → 25.4 ms (33.9) | 2.6 → 1.4 ms (1.7) | 5,665 → 2,095 MiB (2,043) |
| playwright | 216 → 202 ms (172) | 23.9 → 14.9 ms (16.4) | 32.8 → 15.0 ms (16.3) | 1.6 → 0.9 ms (1.0) | 795 → 710 MiB (568) |
| vue | 150 → 139 ms (127) | 72.4 → 53.5 ms (59.6) | 87.8 → 53.0 ms (62.3) | 1.1 → 0.7 ms (0.8) | 636 → 652 MiB (417) |

  幾何平均は base に対して、開く −8.7 %、入力 −59.4 %、1 打鍵の全要求 −58.3 %、閲覧 −43.5 %。`tsrs` に対して、開く +10.8 %、入力
  −11.9 %、1 打鍵の全要求 −11.3 %、閲覧 −13.1 %。editor の 32 cell は 19 勝・4 引き分け・9 敗（この変更の前は 1・2・29）。負けの
  うち 7 が「開く」、2 が next の入力。
- **compiler への影響**：6 つの設定ごとの平均は時間 −0.39〜+0.19 %、上限内。`effect` の `--noEmit`（preset）の +0.81 % は別の機械で
  +0.55 % となり、判定は「再現しない」。`tsrs` に対しては 47 勝、`playwright` の `--noEmit`（1 thread）だけがこの run の機械
  （EPYC 9V45）で 2.9 % 遅い（base も同じ）。
- **答え**：全 session の答えの数と中身が base と同じ（`kpi` の editor の部分が比べる）。
- **残り**：開く時間（`tsrs` より遅い project が残る）。JSDoc の comment を読む時に parse する、library を最終の identity に
  parse する、読み込みの横で bind する、などが次の PR（#1084、slice 5）。peak は `tsrs` より大きい（checker の記録の大きさの差で、
  利用者の 2026-12-31 の判断により配置の書き直しはしない）。

## slice 5：開く時間と、編集中の package の補完（2027-01-01、#1084）

- **merge**：#1084 → `ec4e90def`（head `d59045ab6`、hosted `ci` [53040652677](https://github.com/kazhiramatsu/tsc-rs/actions/runs/53040652677)、`compare` [53040651681](https://github.com/kazhiramatsu/tsc-rs/actions/runs/53040651681)、`kpi` [53040651670](https://github.com/kazhiramatsu/tsc-rs/actions/runs/53040651670)、判定 met、再測なし）。
- **対象**：slice 4 の後に `tsrs` に負けていた 9 cell（開く 7、next の入力 2）。計測の場所と進め方は slice 4 と同じ。
- **開く時間の行**（値は PR の本文）：
  - 全 file の JSDoc の comment を parse していた → 印だけ付け、読む時に parse する（tsgo `Node.JSDoc`・`EagerJSDoc`）。
  - 読み込みが終わってから全 source を bind していた → loader の巡回の横と、worker が source を待つ間に bind する。
  - library を毎回 parse し、最終の identity へ写していた → compiler に埋め込んだ image から作る。
  - `SnapshotFsBuilder` が disk を読む間 lock を持ち、worker 4 本が一つずつ読んでいた → lock は表を見る間と変える間だけ。
  - 大きさを知るために全 root を直列に読んでいた → 大きさは file system に worker が聞く。
  - text を 3 回写し、2 つ持っていた → 一つを共有する。
- **next の入力の行**：編集中の package の書き出しは補完のたびに抽出し直す。alias resolver の checker は file を先に受け取るので、
  足りない file が分かるたびに checker を作り直して抽出もやり直し、しかも毎回同じ file を見つけ直していた。前回の抽出の checker が
  使った program の外の file を覚え、最初から渡す（[53033264296](https://github.com/kazhiramatsu/tsc-rs/actions/runs/53033264296)：入力 −40.3 %、1 打鍵の全要求 −50.9 %）。
- **compiler への影響と直し方**：comment を後で parse する変更だけで、playwright の 1 thread の命令が `--noEmit` で +0.71 %、emit で
  +0.63 % 増えた（binder は +7.1 %）。`NodeArena::node` に足した「戻ってくる」関数の呼び出しのために、呼ばれなくても、node を読む
  全関数が register を退避していた。番地をその場で計算する形にして +0.10 % と −0.18 %（[53037142951](https://github.com/kazhiramatsu/tsc-rs/actions/runs/53037142951)、[53037997139](https://github.com/kazhiramatsu/tsc-rs/actions/runs/53037997139)）。最初の
  head `7212efa04` の `kpi`（[53028129980](https://github.com/kazhiramatsu/tsc-rs/actions/runs/53028129980)）は上限内だったが、この増分があるので merge しなかった。
- **採らなかった案**：source を parse の直後に bind する（[53024366451](https://github.com/kazhiramatsu/tsc-rs/actions/runs/53024366451)：next と playwright +5 %、VS Code +4 %）。
- **結果**（base `c10b127b6` → head、括弧は `tsrs` v7.1.0-beta.tsrs3）：

| project | 開く | 入力 | 1 打鍵の全要求 | 閲覧 | peak |
| --- | ---: | ---: | ---: | ---: | ---: |
| hono | 56.5 → 38.6 ms (49.9) | 4.5 → 4.4 ms (5.2) | 4.9 → 5.0 ms (5.6) | 0.4 → 0.4 ms (0.5) | 382 → 374 MiB (235) |
| zod | 190 → 156 ms (192) | 103 → 102 ms (136) | 82.7 → 81.7 ms (117) | 1.4 → 1.4 ms (1.6) | 912 → 839 MiB (616) |
| effect | 176 → 143 ms (187) | 36.5 → 35.8 ms (36.9) | 41.2 → 40.1 ms (41.6) | 1.7 → 1.7 ms (1.9) | 1,904 → 1,498 MiB (1,187) |
| typescript | 92.3 → 88.1 ms (98.9) | 27.5 → 27.7 ms (30.5) | 38.1 → 38.0 ms (45.9) | 1.6 → 1.5 ms (1.7) | 1,012 → 848 MiB (537) |
| next | 382 → 279 ms (326) | 193 → 108 ms (163) | 151 → 73.9 ms (156) | 1.0 → 1.0 ms (1.1) | 876 → 832 MiB (830) |
| vscode | 1,001 → 853 ms (838) | 25.4 → 25.1 ms (35.2) | 24.9 → 25.3 ms (34.5) | 1.3 → 1.3 ms (1.7) | 2,101 → 1,961 MiB (2,054) |
| playwright | 204 → 158 ms (171) | 16.8 → 16.4 ms (17.6) | 16.6 → 16.2 ms (17.0) | 0.9 → 0.9 ms (1.0) | 713 → 692 MiB (584) |
| vue | 129 → 108 ms (116) | 48.8 → 48.8 ms (55.3) | 48.9 → 48.4 ms (57.4) | 0.6 → 0.6 ms (0.8) | 645 → 632 MiB (431) |

  幾何平均は base に対して、開く −19.4 %、入力 −7.8 %、1 打鍵の全要求 −8.8 %、閲覧 −1.5 %。`tsrs` に対して、開く −13.2 %、入力
  −17.5 %、1 打鍵の全要求 −21.8 %、閲覧 −15.3 %。editor の 32 cell は 30 勝・2 引き分け・0 敗（前は 19・4・9）。引き分けは
  VS Code の「開く」（+1.8 %）と effect の入力（−2.9 %）。
- **compiler の 6 設定**：平均は `--noEmit` が +0.23 %（1 thread）・+0.28 %（既定）・+0.32 %（preset）で、base 自身の再測は
  +0.04 %・−0.32 %・+0.24 %。emit は −0.01 %・−0.03 %・−0.55 %。`tsrs` に対して 48 cell 全勝。
- **答え**：全 session で base と同じ。
- **残り**：VS Code の「開く」は `tsrs` と同程度で、測定機により +1.8〜+7.2 %。読み込みと解決の CPU の合計はほぼ同じで、単独で
  大きな行はない。peak は `tsrs` より大きいまま（slice 4 の「残り」と同じ理由）。

## 起点（slice 1 の途中、名前の表と parse cache の後・並列化の前）

editor と同じ本文、`nice -n 20` の session の時間。差の大きい要求の種類が次の slice の対象。

| project | tsc-rs | tsgo | tsc-rs peak RSS | tsgo peak RSS | 主な差 |
|---|---:|---:|---:|---:|---|
| TypeScript compiler | 60.5 s | 50.3 s | 1.66 GB | 3.28 GB | references（projects をまたぐ） |
| hono | 52.6 s | 23.4 s | 1.10 GB | 0.82 GB | 診断（src と test の project の切り替えのたびの作り直しと検査） |
| zod | 20.9 s | 22.4 s | 1.45 GB | 2.70 GB | （tsc-rs が速い） |
| vue | 23.3 s | 12.3 s | 0.99 GB | 1.00 GB | auto-import の completion |
| playwright-core | 42.0 s | 27.3 s | 1.40 GB | 1.97 GB | auto-import の completion |
| effect | 76.1 s | 64.5 s | 6.20 GB | 6.62 GB | references・completion・診断 |

## 次

- **auto-import の completion**：vue では package ごとの最初の completion が tsc-rs 0.6〜0.8 s、tsgo 0.06 s。tsgo も
  open file が変わるたびに root の node_modules の bucket を作り直すが、package の抽出は実 path ごとに並列で、alias
  resolver は checker が解決した module の file だけを parse cache から読む（`SourceFiles()` は root だけ）。tsc-rs の
  alias resolver は到達できる全 file を先に読み（vitest の 20 root から jsdom の JS を含む 1,054 file、494 ms）、抽出も直列。
- program の作り直しの残り、hono の test file の検査、要求ごとの固定の費用（hover などの中央値は約 1.5 倍）。
