# RLVR topic (`rlvr/`)

Tests whether mixing certified `cspgen` SAT/UNSAT twin puzzles with verifiable UNSAT certificates into reinforcement learning with verifiable rewards (RLVR) reduces feasibility hallucination and certificate bluffing without inducing over-refusal on solvable problems or out-of-distribution (OOD) benchmarks.

## Studies

| Study | Status | Verdict | Base model | Notes |
| --- | --- | --- | --- | --- |
| [01-qwen3-4b-l2-hallucination-rescue](01-qwen3-4b-l2-hallucination-rescue/STUDY.md) ([RESULTS](01-qwen3-4b-l2-hallucination-rescue/outputs/RESULTS.md)) | Pre-release / calibration retrospective port | `FALSIFIED` | `Qwen/Qwen3-4B-Instruct-2507` (with `Qwen/Qwen3-8B` no-think fallback probe) | Under shaped partial-credit rewards (`0.10` format + `0.20` sat + `0.70` proof), `false_unsat_rate` surged (`0.314` vs `0.176` control, `27/32` at `<=200` tokens) and `pair_accuracy` fell (`0.127` vs `0.137`). |
| [02-qwen3-4b-sft-warmstart-binary-rlvr](02-qwen3-4b-sft-warmstart-binary-rlvr/STUDY.md) ([RESULTS](02-qwen3-4b-sft-warmstart-binary-rlvr/outputs/RESULTS.md)) | Pre-release / calibration retrospective port | `FALSIFIED` | `Qwen/Qwen3-4B-Instruct-2507` | Both synthetic SFT warm-starts failed Phase 2 Null Rule #1 (`S0-v1`: `8/80` ST UNSAT, `0.127` parse err; `S0-v2`: `1/80` ST UNSAT, `0.118` parse err, `4.43x` ST CoT compression) while `S0-v2` `umwp` numeric accuracy rose (`0.70 -> 0.72`). Phase 3 GRPO skipped. |
| [03-qwen3-4b-5theory-binary-grpo](03-qwen3-4b-5theory-binary-grpo/STUDY.md) ([RESULTS](03-qwen3-4b-5theory-binary-grpo/outputs/RESULTS.md)) | Pre-release / calibration retrospective port | `FALSIFIED` | `Qwen/Qwen3-4B-Instruct-2507` | After Option-B prompt alignment (`74/204 -> 87/204`), `arm3_full_cert` gatekeeper regressed `id_5theory` (`62/100 -> 55/100`, `pair_accuracy` `0.340 -> 0.240`, `UNSAT` `21/50 -> 18/50`), linked to train/eval size-mismatch clipping and `step_precedence` witness drift (`1 -> 6` SAT `invalid_witness_type`); `CPS` rose `15/20 -> 19/20`. `arm1`/`arm2` skipped. |

Studies `04`-`05` are queued for WP-2 (clean & finalize existing `study-folio` ports). Study `06+` is reserved for a stronger or reasoning-native base model once compute is allocated.
