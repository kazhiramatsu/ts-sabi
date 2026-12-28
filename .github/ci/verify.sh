#!/usr/bin/env bash
# Run one verifier suite on an isolated Actions runner.
set -euo pipefail
export RUST_TEST_THREADS=1 LEAN_NUM_THREADS=1
reports="$PWD/target/verify-reports"
mkdir -p "$reports"
exec > >(tee "$reports/verify.log") 2>&1
lean -j1 --version
node --version

harness_report() {
  local lane=$1 file="$reports/$1.json" result=0
  shift
  target/release/ts-verify --harness --jobs 1 --json "$@" > "$file" || result=$?
  jq -r '
    if .error then .error else
      .cases[] | select(.error != null) | [.case,.error] | @tsv
    end' "$file"
  jq -r '
    select(.cohort) |
    "### \(.cohort.lane) on \(.cohort.platform) \(.cohort.arch)\n",
    "| Cases | Proved | Refuted | Unknown | Node matches | Known differences | P50 ms | P95 ms | Total seconds |",
    "| ---: | ---: | ---: | ---: | ---: | ---: | ---: | ---: | ---: |",
    "| \(.cases|length) | \(.coverage.proved) | \(.coverage.refuted) | \(.coverage.unknown) | \(.coverage.node_matches) | \(.coverage.node_differences) | \(.performance.elapsed.p50_us / 1000) | \(.performance.elapsed.p95_us / 1000) | \(.performance.elapsed_us / 1000000) |\n"
  ' "$file" | tee -a "$GITHUB_STEP_SUMMARY"
  if ((result)); then return "$result"; fi
  jq -e --arg lane "$lane" '
    .schema == 1 and .ok and .failures == 0 and (.cases|length) > 0
    and .cohort.lane == $lane and .cohort.lean_threads == "1" and .performance.workers == 1
    and .coverage.unknown == 0 and .coverage.claims == .coverage.expected_claims
    and (if $lane == "Verify" then .coverage.proved > 0 and .coverage.refuted > 0
         elif $lane == "Node" then .cohort.node == "v25.2.1" and .coverage.node_matches > 0
         else true end)' "$file"
}

case "$1" in
  external)
    # The normal workspace job already checks the non-ignored targets.
    cargo test --locked -p tsc-rs-verify -- --ignored --test-threads=1 | tee "$reports/tests.log"
    grep -Eq 'test result: ok\. [1-9][0-9]* passed' "$reports/tests.log"
    ;;
  check)
    # Includes the whole-library audit, numeric predictions and compiler matrices.
    target/release/ts-verify --check
    ;;
  harness)
    harness_report Syntax --syntax
    harness_report Types --types
    harness_report Verify
    ;;
  node)
    harness_report Node --node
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
