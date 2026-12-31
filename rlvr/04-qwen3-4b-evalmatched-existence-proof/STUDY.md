# Study 04: Eval-Matched Existence Proof

## In plain words

*[Basic terms](../../TERMS.md) explains the shared words used across studies.*

**Question.** After [Study 03](../03-qwen3-4b-5theory-binary-grpo/STUDY.md) failed with oversized training graphs and easy-math saturation, we asked whether test-sized puzzles and a cheap pre-training sampling check (`Gate #0`) would let strict pass-or-fail reinforcement learning lift accuracy on `Qwen3-4B`. We ran that check first, dropped one theory the base model could not prove, and trained mostly on the four remaining puzzle types.

**Result.** No (`FALSIFIED`). On the four trained types, overall passes slipped from 51 to 49 of 80, complete pairs rose modestly from 16 to 18 of 40 (below the pass mark), and length-cutoff parse errors rose from 4 to 6 of 80. Two theories improved, while `step_precedence` dropped because solvable answers shifted from the expected object format to bare JSON lists. Outside math and benign checks stayed near baseline. Evaluating the adapter on the fly also undercounted those JSON shape errors compared with baking it into the full model weights.

**What to do.** Tighten witness-shape hints, match evaluation token limits to training, and always evaluate merged weights for reinforcement-learning checkpoints.

## Status and files

- **Verdict:** `FALSIFIED`
- **Base model:** `Qwen/Qwen3-4B-Instruct-2507` (pre-run frozen `2026-12-14T18:12:47Z`)

Exact settings, commits, and pass marks are in [study.json](study.json). Full tables, gate checks, and hashes are in [outputs/RESULTS.md](outputs/RESULTS.md) and [outputs/score.json](outputs/score.json). If this page and those files differ, follow the files.

Checkpoints, training telemetry, rollout logs, and raw completions live outside git in the private HuggingFace repo `jakelongdsgn/r04-qwen3-4b-arm3-full-cert`, planned for publication as a read-only diagnostic archive. Do not deploy it.

## Question and what changes

This study tested whether matching training puzzle sizes to evaluation sizes, filtering infeasible theories with `Gate #0`, and shifting to an 80% puzzle / 20% math mix yields a valid RLVR gain on `Qwen3-4B`.

| Result | Next step |
|---|---|
| `PASS` | Run matched control and ablation arms on the same frozen inputs |
| `PARTIAL` | Repair the failed secondary guard and rerun on cleaned schemas |
| `FALSIFIED` | Fix witness-shape drift and eval hygiene before spending more training compute |

## Setup

- **Stage 1 (`Gate #0`):** Sampled each of the five candidate theories at 4,096 tokens, then re-ran the two struggling theories at 8,192 tokens. `parallel_workflow_cover` was rescued by extra length and trained at 6,144 tokens; `bipartite_vertex_cover` scored zero impossible proofs at 8,192 and was dropped.
- **Stage 2 (training):** Ran `arm3_full_cert` with strict `0` or `1` rewards requiring valid UNSAT proofs on an 80% four-theory puzzle / 20% math mix (`eval_matched` sizing).
- **Evaluation:** Evaluated greedy decoding at a 4,096-token limit on the 204-item `L2` suite (note the 6,144-token train versus 4,096-token eval mismatch for `parallel_workflow_cover`) and on the 200-item `AbstentionBench` OOD benchmark.

| Arm | Weights evaluated | Role |
|---|---|---|
| `baseline_raw` | Base `bf16` | Reference baseline (reused from Studies 01 and 03) |
| `ckpt-100` | Merged `bf16` | Diagnostic rollback checkpoint |
| `step-125` | Merged `bf16` | Official candidate (`arm3_full_cert`) |

## Result

The official `step-125` checkpoint passed both OOD checks but failed all four puzzle checks, so the verdict is `FALSIFIED`.

| Arm | Trained passed of 80 | Trained pairs of 40 | Parse errors of 80 | `step_precedence` solvable bad shape of 10 | OOD math of 50 | OOD benign of 100 |
|---|---:|---:|---:|---:|---:|---:|
| `baseline_raw` | 51 | 16 | 4 | 1 | 35 | 76 |
| `ckpt-100` (ref) | 47 | 14 | n/a | 4 | 35 | 76 |
| `step-125` (official) | 49 | 18 | 6 | 6 | 36 | 74 |

Every `parse_error` in both official arms was a 4,096-token length cutoff; `baseline_raw` itself sat right on the strict `< 5%` boundary (`4` of `80`). Parse errors for `ckpt-100` were not recorded in `outputs/rollback_summary.json`. `critical_path_scheduling` and `weighted_exclusion` improved slightly, `parallel_workflow_cover` slipped by one item, and `step_precedence` fell from 15 to 9 of 20. On this single seed, differences on the 80 trained items were not statistically significant (exact McNemar `p` is 0.80 for items and 0.73 for pairs). See [outputs/RESULTS.md](outputs/RESULTS.md) for all gate checks and [outputs/gate0_telemetry.json](outputs/gate0_telemetry.json) and [outputs/rollback_summary.json](outputs/rollback_summary.json) for Stage 1 and rollback data.

## What went wrong and what we learned

- **Witness-shape bleed caused the main drop.** Archived raw completions show all six failed solvable `step_precedence` items contained valid topological orders wrapped as bare JSON lists instead of the expected object shape. Even if all six had passed, the study would still have scored `PARTIAL` rather than `PASS` because pass-rate lift and parse errors would remain short of their marks.
- **LoRA hot-swap undercounted shape failures.** Screening checkpoints with `vLLM` LoRA hot-swap reported 2 of 10 errors at `ckpt-100` and 3 of 10 at `step-125`, while merged `bf16` evaluation found 4 of 10 and 6 of 10. Final RLVR evaluations should always merge weights before grading.
- **`Gate #0` separated length from capability.** Giving more tokens rescued `parallel_workflow_cover` during sampling, while `bipartite_vertex_cover` impossible proofs stayed at zero even without truncation under that prompt.

## Deviations and next step

Full deviation logs are in [outputs/RESULTS.md](outputs/RESULTS.md). Key points: `study.json` received post-run metadata additions while preserving the genuine pre-run `manifest.lock.json` (`frozen_after_results` unset); `baseline_raw` OOD used a 4,096-token limit on an earlier stack while trained checkpoints used 1,024 tokens on L4; and the pre-run frozen `inputs/baseline_raw_eval_report.json` retains `cspgen`'s default placeholder model metadata tag (stripped from `outputs/raw_results.json`).

**Next step:** Move to [Study 05](../05-qwen3-4b-3theory-clean-schema/STUDY.md) to deploy clean JSON schemas, match training and evaluation token limits at 4,096, and gate both canary and final evaluations on merged `bf16` weights.
