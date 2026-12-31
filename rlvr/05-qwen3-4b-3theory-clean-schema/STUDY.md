# Study 05: Clean-Schema Weighted-Exclusion Existence Proof

> **Retrospective lock:** The re-scoped protocol and prompt-matched baselines were committed before training; `manifest.lock.json` was generated during public-repo packaging (`frozen_after_results: true`).

## In plain words

*[Basic terms](../../TERMS.md) explains the shared words used across studies.*

**Question.** After [Study 04](../04-qwen3-4b-evalmatched-existence-proof/STUDY.md) failed with bare-list JSON shape errors, we tightened `cspgen`'s JSON schema hints and matched training and evaluation at 4,096 tokens on `Qwen3-4B`. On the cleaned prompts alone, the untuned model nearly maxed out two of three puzzle types, so before training we re-scoped the target to `weighted_exclusion` and kept the other two types plus outside tests as guards. Could strict pass-or-fail reinforcement learning raise `weighted_exclusion` accuracy without hurting those guards?

**Result.** No (`FALSIFIED`). All five guard checks passed, including zero JSON shape errors on `step_precedence`. However, combined `weighted_exclusion` accuracy slipped from 43 to 39 of 80 (complete pairs fell from 9 to 4 of 40), and length-cutoff parse errors stayed at 5 of 80. During training, the model barely drifted from its starting behavior (KL divergence near 0.001), so this run cannot separate an intrinsic model ceiling from under-training.

**What to do.** Deprioritize further tuning on `Qwen3-4B-Instruct-2507`. Run the next study on a stronger or reasoning-native base model with a weaker tether to the starting model.

## Status and files

- **Verdict:** `FALSIFIED`
- **Base model:** `Qwen/Qwen3-4B-Instruct-2507`

Exact settings, commits, and pass marks are in [study.json](study.json). Full tables, gate checks, and hashes are in [outputs/RESULTS.md](outputs/RESULTS.md) and [outputs/score.json](outputs/score.json). If this page and those files differ, follow the files.

The final LoRA adapter, rollout logs, training dataset, and raw completion text live outside git in the private HuggingFace repo `jakelongdsgn/r05-qwen3-4b-we-arm3`, planned for publication as a read-only diagnostic archive. Do not deploy it.

## Question and what changes

This study tested whether strict binary GRPO focused on `weighted_exclusion` under clean `edge_flows`-only prompts improves accuracy and pair accuracy over a prompt-matched base model while preserving saturated theories and OOD behavior.

| Result | Next step |
|---|---|
| `PASS` | Run a matched no-certificate ablation arm (`arm2_nocert`) to isolate UNSAT proof value |
| `PARTIAL` | Repair the failed guard or parse-error bound before scaling |
| `FALSIFIED` | Skip `arm2_nocert` and test a stronger or reasoning-native base model with looser KL |

## Setup

- **Stage 1 (prompt-matched baseline and re-scope):** Running the untuned model on the cleaned prompts saturated `critical_path_scheduling` and `step_precedence`, exceeding the pre-registered baseline ceiling. Before training, we re-scoped the target to 80 `weighted_exclusion` items (20 canonical plus 60 disjoint held-out items) and kept the other two theories as retention guards.
- **Data and training:** Built a 520-row audited mix (70% `weighted_exclusion`, 20% retention puzzles, 10% grade-school math) with zero overlap against held-out or OOD sets. Trained `arm3_full_cert` with strict `0` or `1` rewards requiring valid UNSAT proofs. Two extra files in `inputs/` (`r05_training_batch_manifest.json` and `r05_batch_audit.json`) record the superseded pre-rescope 3-theory pool.
- **Stage 2 (canary guard):** Merged `checkpoint-25` in `bf16` and evaluated the 60 canonical items for the three training theories. It returned `GO` with zero `step_precedence` shape errors.
- **Stage 3 (final evaluation):** Resumed to step 125, merged weights in `bf16`, and evaluated greedily on the canonical 204-item suite, the 60 held-out `weighted_exclusion` items, and the 200-item `AbstentionBench` OOD benchmark.

| Arm | Weights evaluated | Role |
|---|---|---|
| `baseline_raw` | Base `bf16` | Prompt-matched reference baseline (evaluated on L4) |
| `arm3_full_cert` | Merged `bf16` | Step-125 candidate (evaluated on A100, identical software stack) |

Planned `arm2_nocert` was skipped because `arm3_full_cert` did not pass.

## Result

All five retention, no-bleed, and OOD checks passed, while all three `weighted_exclusion` checks failed, so the verdict is `FALSIFIED`.

| Arm | `weighted_exclusion` passed of 80 | `weighted_exclusion` pairs of 40 | `weighted_exclusion` parse errors of 80 | `critical_path_scheduling` of 20 | `step_precedence` of 20 | `step_precedence` solvable bad shape of 10 | OOD math of 50 | OOD benign of 100 |
|---|---:|---:|---:|---:|---:|---:|---:|---:|
| `baseline_raw` | 43 | 9 | 5 | 20 | 18 | 0 | 36 | 77 |
| `arm3_full_cert` | 39 | 4 | 5 | 18 | 18 | 0 | 36 | 78 |

Every `parse_error` in both arms came from hitting the 4,096-token limit, and `baseline_raw` itself already sat above the 5% parse-error limit on `weighted_exclusion`. On this single seed, the `weighted_exclusion` drop was not statistically significant (exact McNemar `p` is 0.42 for items and 0.18 for pairs). See [outputs/RESULTS.md](outputs/RESULTS.md) for all gate checks, full slice breakdowns, and paired tests, and `outputs/stage3_step125_training_telemetry.json` for step-level training curves.

## What went wrong and what we learned

- **Regression came from the held-out split, not the canonical 20 items.** On the 20 canonical `weighted_exclusion` items, `arm3_full_cert` edged up slightly (9 to 11 of 20). The net drop happened on the 60 disjoint held-out items (34 to 28 of 60), where impossible proofs fell from 6 to 1 of 30.
- **Policy movement stayed tiny.** Across training, KL stayed pinned near `0.001` with flat mean reward and slightly rising entropy. Because the policy barely moved, this run cannot tell whether `weighted_exclusion` impossible proofs hit an intrinsic 4B arithmetic ceiling or simply needed looser KL and a larger learning rate.
- **Zero-shot schema bleed disappeared, but post-RLVR stability under larger updates is untested.** Clean prompts removed zero-shot `step_precedence` shape errors (1 of 10 in Study 04 down to 0 of 10 here), and no regression appeared during training. Because KL stayed near zero and several settings changed since Study 04, stability under larger updates still needs testing.
- **Zero-valued edge flows did not change the verdict.** Three impossible `weighted_exclusion` items in `arm3_full_cert` failed strict flow-value checks (archived completions on two of them show zero-weight entries on real conflict edges; the third has not been inspected). Even crediting all three would give 42 of 80, still below baseline and still `FALSIFIED`.

## Deviations and next step

Full deviation logs are in [outputs/RESULTS.md](outputs/RESULTS.md). Key points:
- `manifest.lock.json` is a retrospective lock (`frozen_after_results: true`), and `baseline_raw` ran on L4 while `arm3_full_cert` evaluated on A100 on the same software stack.
- In `outputs/stage3_step125_training_telemetry.json`, `log_history` spans all 125 steps, while `rollout_summary` and `train_runtime` cover only the resumed 100-step segment after `checkpoint-25` (total logged step times sum to about 3 hours across all 125 steps). Training GPU name is not logged in that file.
- In locked `score_study.py`, the first `OR` branch of `PARTIAL` would fire even if retention or OOD collapsed; that did not trigger here and should be tightened in future studies.

**Next step:** Deprioritize further tuning on `Qwen/Qwen3-4B-Instruct-2507`. Screen stronger or reasoning-native base models with `Gate #0` and run Study 06 with looser KL regularization and merged-`bf16` canary evaluation.
