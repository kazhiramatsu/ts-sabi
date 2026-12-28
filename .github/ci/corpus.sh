#!/usr/bin/env bash
# The corpus tests use the same case list and pinned TypeScript revision.
set -euo pipefail
export RUST_TEST_THREADS=1
reports="$PWD/target/corpus-reports"
mkdir -p "$reports"
export TSRS_API_TSGO="$RUNNER_TEMP/encodings"
export TSRS_API_CORPUS="$TSRS_API_TSGO/corpus.tsv"
export TSRS_API_REPORT="$reports/api.txt"
export TSRS_API_DIFFERENCES="$reports/differences.tsv"
python3 scripts/typescript7.py setup
python3 scripts/api_encoder_dump.py fixtures --check
python3 scripts/api_encoder_dump.py corpus "$TSRS_API_TSGO"
test -s "$TSRS_API_CORPUS"

# Keep all rows for the encoder report. The emitter accepts UTF-8 text.
# Pick a real input from each suite for the string-table diagnostic.
node --input-type=module <<'NODE' > "$reports/strings.txt"
import assert from "node:assert/strict";
import { isUtf8 } from "node:buffer";
import { readFileSync, writeFileSync } from "node:fs";
const files = [], sample = new Map();
for (const row of readFileSync(process.env.TSRS_API_CORPUS, "utf8").trimEnd().split("\n")) {
  const [index, name, path] = row.split("\t");
  const suite = name.split("/")[1];
  assert.match(index, /^\d+$/);
  if (!isUtf8(readFileSync(path))) continue;
  if (!sample.has(suite)) sample.set(suite, index);
  files.push(path);
}
assert.deepEqual([...sample.keys()].sort(), ["compiler", "conformance"]);
writeFileSync("target/emitter-flag-oracle-files.txt", files.join("\n")+"\n");
console.log([...sample.values()].join(","));
NODE
TSRS_API_STRINGS=$(cat "$reports/strings.txt")
export TSRS_API_STRINGS
cargo test --locked -p tsc-rs-api --test tsgo_corpus -- --ignored --show-output --format pretty --color never \
  2>&1 | tee "$reports/encoder.log"
grep -q '^test result: ok\. 2 passed' "$reports/encoder.log"
read -r label same slash total < "$TSRS_API_REPORT"
[[ "$label" == identical && "$slash" == / && "$total" == "$(wc -l < "$TSRS_API_CORPUS")" ]]
((same + $(wc -l < "$TSRS_API_DIFFERENCES") == total))

# Each known issue has an exact input path and first differing field.
# A repaired input cannot offset a regression in another one. Preserve
# the two lists in the artifact even if the aggregate count changes.
expected=ratchets/ts71/api-7.1.0-dev-aa814927.tsv
export LC_ALL=C
sort -cu "$expected"
sort -cu "$TSRS_API_DIFFERENCES"
comm -13 "$expected" "$TSRS_API_DIFFERENCES" > "$reports/new.tsv"
comm -23 "$expected" "$TSRS_API_DIFFERENCES" > "$reports/removed.tsv"
{
  echo "### API encoder"
  echo "$same of $total case files have identical encodings."
  echo "$(wc -l < "$reports/new.tsv") new and $(wc -l < "$reports/removed.tsv") removed path and category pairs."
  echo "See differences.tsv for every affected path and api.txt for record details."
} >> "$GITHUB_STEP_SUMMARY"
if [[ -s "$reports/new.tsv" ]]; then
  echo "New API encoding differences or additional undecodable inputs" >&2
  cat "$reports/new.tsv" >&2
  exit 1
fi
((total >= 12831 && same >= 12797 && same <= total))
if grep -Eq '^[[:space:]]*[0-9]+ panic ' "$TSRS_API_REPORT"; then
  echo "The API encoder caught a panic." >&2
  exit 1
fi
cargo test --locked -p tsc-rs-emitter --lib forward_flags_match_the_old_classifier_on_corpus_files \
  -- --ignored --show-output --format pretty --color never 2>&1 | tee "$reports/emitter.log"
grep -q '^test result: ok\. 1 passed' "$reports/emitter.log"
grep -o 'flag oracle: .*' "$reports/emitter.log" >> "$GITHUB_STEP_SUMMARY"

# Publish only successful test records. The gate compares the full names
# against Cargo's independent workspace inventory from the Rust job.
sed -n 's/^test \(.*\) \.\.\. ok$/\1/p' "$reports"/{encoder,emitter}.log | sort > "$reports/passed.txt"
jq -Rsr '"tests=" + (split("\n") | map(select(length > 0)) | tojson)' \
  "$reports/passed.txt" >> "$GITHUB_OUTPUT"
