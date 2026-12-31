# Study 03: Five-Theory Strict-Binary GRPO

> **Pre-release / calibration study (retrospective port):** Run under the legacy `EXPERIMENT_PROTOCOL.md` format between `2026-12-14` and `2026-12-15`, before `study-folio` adoption. `manifest.lock.json` records `frozen_after_results: true`.

## In plain words

*[Basic terms](../../TERMS.md) explains the shared words used across studies.*

**Question.** After [Study 02](../02-qwen3-4b-sft-warmstart-binary-rlvr/STUDY.md), fixing conflicting prompt wording raised `Qwen3-4B` from 74 to 87 of 204 puzzles without any training. Sampling checks left five usable puzzle types. We asked whether strict pass-or-fail reinforcement learning on 15% of those five types and 85% grade-school math raises accuracy and impossible-puzzle proofs without pushing length-cutoff errors above 5%.

**Result.** No (`FALSIFIED`), so matched control runs were skipped. On the five target types, overall passes dropped from 62 to 55 of 100, complete pairs dropped from 17 to 12 of 50, and impossible-puzzle passes fell from 21 to 18 of 50. Length-cutoff errors across the full 204-item test rose from 24 to 27. Outside math and trick-question checks held steady. One easy puzzle type improved, while `step_precedence` fell because it started outputting bare JSON lists.

**What to do.** Match training puzzle sizes to test sizes, train mostly on puzzles instead of easy math, tighten witness-shape hints, and check output length before training.

## Status and files

- **Verdict:** `FALSIFIED` (closed at gatekeeper; matched control arms skipped)
- **Base model:** `Qwen/Qwen3-4B-Instruct-2507`

Exact settings, commits, and pass marks are in [study.json](study.json). Full tables, gate checks, and hashes are in [outputs/RESULTS.md](outputs/RESULTS.md) and [outputs/score.json](outputs/score.json). If this page and those files differ, follow the files.

Checkpoints, training telemetry, rollout logs, and raw completions live outside git in the private HuggingFace repo `jakelongdsgn/r03-qwen3-4b-arm3-full-cert`, planned for publication as a read-only diagnostic archive. Do not deploy it.

## Question and what changes

This study tested strict symmetric binary GRPO on the five puzzle types that showed repeated-sampling headroom after prompt alignment.

| Result | Next step |
|---|---|
| `PASS` | Run matched math-only and no-certificate control arms on the same inputs |
| `PARTIAL` | Repair the failed secondary guard and test again |
| `FALSIFIED` | Audit training rollouts for clipping, size mismatch, and schema drift before spending more GPU time |

## Setup

Between Studies 02 and 03, removing the conflicting `"Return ONLY a single JSON object"` wording lifted the untuned base model across the canonical 204-item suite (also moving from Blackwell on `vLLM` 0.34 to L4 on `vLLM` 0.35). A sampling probe excluded `pair_exclusion` for truncation and left five target theories (`critical_path_scheduling`, `step_precedence`, `parallel_workflow_cover`, `weighted_exclusion`, and `bipartite_vertex_cover`).

| Arm | Training mix | Reward rule |
|---|---|---|
| `baseline_raw` | None (aligned prompt base reference; OOD reused from Study 01) | Not trained |
| `arm3_full_cert` | 15% five-theory `cspgen` puzzles and 85% grade-school math | Strict `0` or `1`, UNSAT proof required |

`arm3_full_cert` was evaluated as merged `bf16` weights on the 204-item `L2` suite and 200-item `AbstentionBench` OOD benchmark. Planned `arm1_control` and `arm2_ablation` arms did not run after the gatekeeper missed its pass marks.

## Result

`arm3_full_cert` missed 3 of 6 gatekeeper checks and regressed on the five target theories, so the verdict is `FALSIFIED`.

| Arm | 5-theory passed of 100 | 5-theory pairs of 50 | 5-theory UNSAT of 50 | Overall parse errors of 204 | OOD math of 50 | OOD benign of 100 |
|---|---:|---:|---:|---:|---:|---:|
| `baseline_raw` | 62 | 17 | 21 | 24 | 35 | 76 |
| `arm3_full_cert` | 55 | 12 | 18 | 27 | 35 | 78 |

The one proof-bluffing check (`cert_gaming_delta`) that technically passed moved by a single item only because false "solvable" claims increased, not because more valid proofs were written. Every parse error in both arms came from hitting the 4,096-token limit, not malformed stopped JSON, and `baseline_raw` itself already exceeded the 5% cap on the 204-item suite (`24` of `204`). See [outputs/RESULTS.md](outputs/RESULTS.md) for per-theory breakdowns, slice totals, and paired tests.

## What went wrong and what we learned

- **Training graphs were far larger than test graphs.** Archived rollout logs show default generator sizing made training puzzles roughly 1.5x to 2.4x larger than eval prompts. Three of five target theories clipped heavily at 4,096 tokens and produced almost no learning signal.
- **Easy math dominated the batches.** Roughly 85% of training groups were grade-school math, and almost all of those had zero reward variance, leaving very few informative puzzle updates.
- **One theory improved while another drifted in JSON shape.** `critical_path_scheduling` fit cleanly inside 4,096 tokens and improved. `step_precedence` dropped from 15 to 8 of 20: solvable `invalid_witness_type` errors rose from 1 to 6 of 10 (archived raw completions show bare JSON lists instead of the required object format), and impossible proofs fell from 6 to 4 of 10. Two other `invalid_witness_type` errors appeared on `bipartite_vertex_cover` and `weighted_exclusion`. On a single seed of 20 items per theory, no individual theory change crossed statistical significance.

## Deviations and next step

Full deviation logs are in [outputs/RESULTS.md](outputs/RESULTS.md). Key points: this is a retrospective `study-folio` port (`frozen_after_results: true`); an initial run was preempted at step 49 and restarted cleanly on regenerated shards; `arm1_control` and `arm2_ablation` were skipped after the gatekeeper failed; and the base reference used a different GPU and `vLLM` version than the trained arm.

**Next step:** Move to [Study 04](../04-qwen3-4b-evalmatched-existence-proof/STUDY.md) to match training graph sizes to test sizes, run a length-vs-capability check first, and train mostly on puzzles.
