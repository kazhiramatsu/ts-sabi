#!/usr/bin/env bash
# Run one verifier suite on an isolated Actions runner.
set -euo pipefail
export RUST_TEST_THREADS=1 LEAN_NUM_THREADS=1
reports="$PWD/target/verify-reports"
mkdir -p "$reports"
exec > >(tee "$reports/verify.log") 2>&1
lean -j1 --version
node --version
jobs=${VERIFY_JOBS:-1}

external_tests() {
  # Cargo enumerates the ignored tests in each test binary. Use the full,
  # sorted inventory on every runner so new tests are included automatically.
  local shard=$1
  local -a cargo_test=(cargo test --locked -p tsc-rs-verify -- --ignored --color never)
  "${cargo_test[@]}" --list --format pretty > "$reports/list.log"
  sed -n 's/: test$//p' "$reports/list.log" | LC_ALL=C sort > "$reports/inventory.txt"
  local total
  total=$(wc -l < "$reports/inventory.txt")
  ((total >= 81))
  awk -v shard="$shard" '(NR-1) % 3 == shard-1' "$reports/inventory.txt" > "$reports/assigned.txt"
  local -a assigned
  mapfile -t assigned < "$reports/assigned.txt"
  ((${#assigned[@]} > 0))
  "${cargo_test[@]}" --test-threads=1 --format pretty --exact "${assigned[@]}" | tee "$reports/tests.log"
  sed -n 's/^test \(.*\) \.\.\. ok$/\1/p' "$reports/tests.log" | LC_ALL=C sort > "$reports/passed.txt"
  diff -u "$reports/assigned.txt" "$reports/passed.txt"
  echo "External tests $shard/3 passed ${#assigned[@]} of $total registered tests." >> "$GITHUB_STEP_SUMMARY"
}

harness_report() {
  local lane=$1 workers=$2 file="$reports/$1.json" result=0
  shift 2
  target/release/ts-verify --harness --jobs "$workers" --json "$@" > "$file" || result=$?
  jq -r '
    if .error then .error else
      .cases[] | select(.error != null) | [.case,.error] | @tsv
    end' "$file"
  jq -r '
    def rounded: (. * 100 | round) / 100;
    select(.cohort) |
    "### \(.cohort.lane) on \(.cohort.platform) \(.cohort.arch)\n",
    "| Workers | Cases | Proved | Refuted | Unknown | Node matches | Known differences | P50 ms | P95 ms | Total seconds |",
    "| ---: | ---: | ---: | ---: | ---: | ---: | ---: | ---: | ---: | ---: |",
    "| \(.performance.workers) | \(.cases|length) | \(.coverage.proved) | \(.coverage.refuted) | \(.coverage.unknown) | \(.coverage.node_matches) | \(.coverage.node_differences) | \(.performance.elapsed.p50_us / 1000) | \(.performance.elapsed.p95_us / 1000) | \(.performance.elapsed_us / 1000000) |\n",
    "The full batch processed \(.performance.batch_cases_per_minute | rounded) cases/minute.",
    (if .performance.checked_claims > 0 then
      "Including \(.performance.cold_build_us / 1000000 | rounded) seconds of build time, the verifier checked \(.performance.cold_checked_claims_per_minute | rounded) claims/minute."
     else empty end),
    (if .performance.memory.child_rss_bytes then
      "Peak RSS of a child process was \(.performance.memory.child_rss_bytes / 1048576 | rounded) MiB."
     else empty end), ""
  ' "$file" | tee -a "$GITHUB_STEP_SUMMARY"
  if ((result)); then return "$result"; fi
  jq -e --arg lane "$lane" --argjson workers "$workers" '
    .schema == 1 and .ok and .failures == 0 and (.cases|length) > 0
    and .cohort.lane == $lane and .cohort.lean_threads == "1" and .performance.workers == $workers
    and .coverage.unknown == 0 and .coverage.unaccounted == 0
    and .coverage.claims == .coverage.expected_claims
    and (if $lane == "Verify" then .coverage.proved > 0 and .coverage.refuted > 0
         elif $lane == "Node" then .cohort.node == "v25.2.1" and .coverage.node_matches > 0
         else true end)' "$file"
  # Stable evidence for reviewing a change in scheduling or runner speed.
  # Keep all inputs, decisions and call counts, omitting only timings.
  jq -S '{coverage,cases:[.cases[] | del(.elapsed_us,.lean.search_us,.lean.proof_us,
    .reference_script_parse_us,.reference_typecheck_us,.rust_script_parse_us,
    .rust_typecheck_us,.verify_us)]}' "$file" > "$reports/$lane.results.json"
}

case "$1" in
  external-[123])
    external_tests "${1#external-}"
    ;;
  check)
    # Includes the whole-library audit, numeric predictions and compiler matrices.
    target/release/ts-verify --check --jobs "$jobs"
    ;;
  harness)
    harness_report Syntax 1 --syntax
    harness_report Types "$jobs" --types
    harness_report Verify "$jobs"
    # All stages must cover the same inputs in order, regardless of completion order.
    jq -se '
      map([.cases[] | [.case,.input_hash,.iteration]]) |
      .[0] == .[1] and .[0] == .[2] and (.[0] | length) >= 743
    ' "$reports"/{Syntax,Types,Verify}.json
    ;;
  node)
    harness_report Node 1 --node
    ;;
  interop)
    mv target/ci-js-proof "$RUNNER_TEMP/javascript-lean"
    export JS_PROOF="$RUNNER_TEMP/javascript-lean/js-proof"
    cmp proofs/lean-toolchain "$RUNNER_TEMP/javascript-lean/lean-toolchain"
    node proofs/interop/check.mjs
    node proofs/interop/check.mjs --typed
    ;;
  *) echo "Unknown verifier suite $1" >&2; exit 2 ;;
esac
