// The complete inventory comes from Cargo on the current checkout. These
// rough seconds from runs 52227120736 and 52255005021 only affect ordering.
// Use the short-test estimate for new or renamed cases.
import assert from "node:assert/strict";
import { readFileSync, writeFileSync } from "node:fs";
import { join } from "node:path";

const seconds = new Map([
  ["tests::runtime::string_reads_require_a_safe_receiver_and_an_own_property_on_every_typed_path", 740],
  ["tests::runtime::emitted_project_runtime_contract_and_external_client", 310],
  ["tests::execution::state_history_and_heap_clients_replay_without_search", 310],
  ["tests::runtime::emitted_runtime_witnesses_are_proofs_and_unsupported_is_not_a_witness", 250],
  ["tests::execution::rejected_effects_and_async_contracts_never_publish_javascript", 240],
  ["tests::uniqueness_is_a_separate_source_goal", 180],
  ["tests::equivalence_binds_both_source_files_and_matching_names", 150],
  ["tests::postconditions_are_checked_on_unreturned_candidates", 140],
  ["tests::execution::source_only_certificates_bind_all_claims_and_reject_unsupported_domains", 130],
  ["tests::counterexamples_and_unknown_are_distinct", 130],
  ["tests::runtime::guarded_surrogate_reads_in_a_contract_have_own_property_proofs", 120],
  ["tests::projects::project_certificate_replay_and_external_client", 100],
]);

const [reports, shard] = process.argv.slice(2);
assert.match(shard, /^[123]$/);
const inventory = readFileSync(join(reports, "inventory.txt"), "utf8").trimEnd().split("\n");
assert.equal(new Set(inventory).size, inventory.length, "duplicate external test name");
assert.ok(inventory.length >= 81 && inventory.every(Boolean), "incomplete external test inventory");

// Stable ties use the byte-sorted input and then the lowest shard number.
const cost = name => seconds.get(name) ?? 20;
const loads = [0, 0, 0], groups = loads.map(() => []);
for (const name of inventory.toSorted((a, b) => cost(b) - cost(a))) {
  const lane = loads.indexOf(Math.min(...loads));
  groups[lane].push(name);
  loads[lane] += cost(name);
}
const compare = (a, b) => Buffer.compare(Buffer.from(a), Buffer.from(b));
assert.deepEqual(groups.flat().sort(compare), inventory);
const plan = groups.map((names, i) => ({
  shard: i + 1, estimatedSeconds: loads[i], tests: names.sort(compare),
}));
writeFileSync(join(reports, "plan.json"), JSON.stringify(plan, null, 2) + "\n");
writeFileSync(join(reports, "assigned.txt"), groups[Number(shard) - 1].join("\n") + "\n");
