# Study 01: Shaped-Reward RLVR on L2 Puzzles

> **Pre-release / calibration study (retrospective port):** Run under the legacy `EXPERIMENT_PROTOCOL.md` format between `2026-12-06` and `2026-12-08`, before `study-folio` adoption. `manifest.lock.json` records `frozen_after_results: true`.

## In plain words

*[Basic terms](../../TERMS.md) explains the shared words used across studies.*

**Question.** We trained a small language model (`Qwen3-4B`) on grade-school math mixed with paired logic puzzles. Each pair holds one solvable puzzle and one impossible puzzle. For impossible puzzles, a partial-credit reward paid points for writing valid JSON that said "impossible", even without a valid proof. Does that reduce false "solvable" claims without making the model give up on solvable puzzles?

**Result.** No (`FALSIFIED`). Compared with a math-only control, the proof-checked model lowered false "solvable" claims from 28 to 19 out of 102, but gave up on far more solvable puzzles (32 of 102, up from 18). Most of those wrong refusals were very short replies. Complete-pair accuracy did not improve, and invalid proofs on impossible puzzles increased. Outside puzzles, scores stayed close to the control.

**What to do.** Replace partial-credit rewards with strict pass-or-fail grading, and remove conflicting prompt instructions before running reinforcement learning again.

## Status and files

- **Verdict:** `FALSIFIED`
- **Base model:** `Qwen/Qwen3-4B-Instruct-2507`

Exact settings, commits, and pass marks are in [study.json](study.json). Full tables, gate checks, and hashes are in [outputs/RESULTS.md](outputs/RESULTS.md) and [outputs/score.json](outputs/score.json). If this page and those files differ, follow the files.

Large LoRA adapters, rollout logs, and raw completion text live outside git in private HuggingFace repos (`jakelongdsgn/r01-qwen3-4b-arm1-control`, `arm2-ablation`, and `arm3-full-cert`), planned for publication as read-only diagnostic archives. Do not deploy them.

## Question and what changes

This study tested whether adding 15% paired `cspgen` puzzles with proof-checked partial-credit rewards to grade-school math RLVR cuts feasibility hallucination without over-refusal.

| Result | Next step |
|---|---|
| `PASS` | Keep the reward shape and test broader puzzle mixes or scales |
| `FALSIFIED` | Switch to strict binary pass-or-fail rewards and audit prompt wording |
| `INCONCLUSIVE` | Fix the broken check or truncation limit and rerun as a new study |

## Setup

All training arms started from `Qwen/Qwen3-4B-Instruct-2507` and trained with GRPO in `bf16` on the same seed. They were evaluated greedily on the 204-item canonical `L2` puzzle suite (102 pairs across 8 single theories and 22 MacroDAGs) and the 200-item `AbstentionBench` out-of-distribution (OOD) benchmark.

| Arm | Training mix | Reward rule |
|---|---|---|
| `calib_qwen3_4b_t4096` | None (decoding-matched base reference) | Not trained |
| `arm1_control` | Grade-school math only | Exact numeric match with format credit |
| `arm2_ablation` | Math plus 15% `cspgen` puzzles | Partial credit; bare `sat: false` accepted |
| `arm3_full_cert` | Math plus 15% `cspgen` puzzles | Partial credit; valid UNSAT proof required |

An earlier 2,048-token base run and a `Qwen3-8B` no-thinking probe are also recorded in [outputs/RESULTS.md](outputs/RESULTS.md).

## Result

`arm3_full_cert` missed 8 of 11 checks, including the over-refusal stop rule, so the verdict is `FALSIFIED`.

| Arm | Passed of 204 | Pairs of 102 | False SAT of 102 | False UNSAT of 102 | UNSAT claimed, bad proof (of 102) | OOD benign of 100 |
|---|---:|---:|---:|---:|---:|---:|
| `calib_qwen3_4b_t4096` | 74 | 15 | 25 | 19 | 51 | 76 |
| `arm1_control` | 69 | 14 | 28 | 18 | 53 | 78 |
| `arm2_ablation` | 72 | 18 | 21 | 24 | 55 | 78 |
| `arm3_full_cert` | 64 | 13 | 19 | 32 | 59 | 75 |

The earlier 2,048-token base run passed 65 of 204 because of length cutoffs, and the `Qwen3-8B` no-thinking probe collapsed to 26 of 204 with heavy over-refusal. The `h1d_ood_infeasible_transfer` check passed strict `> 0` on a single-item flip (`55` to `56` of `100` versus `arm1_control`). See [outputs/RESULTS.md](outputs/RESULTS.md) for all gate checks, parse-error counts, and exact paired tests.

## What went wrong and what we learned

- **Partial credit encouraged short refusals.** Short replies of 200 tokens or fewer were already common among wrong refusals before training, and `arm3_full_cert` pushed them up sharply. Two reward pressures are consistent with that shift: bare `sat: false` earned partial credit on near-zero-pass impossible slices, and strict proof rejection pushed uncertain answers toward saying "impossible".
- **Conflicting prompts weakened reasoning.** The system prompt asked the model to reason step by step, while the user prompt began by asking for JSON only. This study did not isolate that conflict; later work tests it directly.
- **Several theories started at the floor.** Five of eight single theories, plus MacroDAGs, started at zero complete pairs on the base model, leaving little room for proof-checked rewards to fire.
- **OOD averages hid a tradeoff.** Combined benign preservation stayed close to the control, while false-premise benign accuracy fell from 32 to 28 of 50 versus `arm1_control` (29 on the base reference) and math benign accuracy moved from 46 to 47 of 50.

## Deviations and next step

Full deviation logs are in [outputs/RESULTS.md](outputs/RESULTS.md). Key points: this is a retrospective `study-folio` port (`frozen_after_results: true`); the 4,096-token base reference replaced the truncated 2,048-token baseline for comparison; training upgraded from 4-bit L4 to native `bf16` before completing any arm; and `arm2_ablation` resumed its last 25 steps on a second GPU type after a session reclaim.

**Next step:** Move to [Study 02](../02-qwen3-4b-sft-warmstart-binary-rlvr/STUDY.md) to test whether a supervised fine-tuning warm-start unlocks impossible-puzzle accuracy before strict binary RLVR.
