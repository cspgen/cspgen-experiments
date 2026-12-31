# RLVR topic (`rlvr/`)

Tests whether mixing certified `cspgen` SAT/UNSAT twin puzzles with verifiable UNSAT certificates into reinforcement learning with verifiable rewards (RLVR) reduces feasibility hallucination and certificate bluffing without inducing over-refusal on solvable problems or out-of-distribution (OOD) benchmarks.

## Studies

| Study | Status | Verdict | Base model | Notes |
| --- | --- | --- | --- | --- |
| [01-qwen3-4b-l2-hallucination-rescue](01-qwen3-4b-l2-hallucination-rescue/STUDY.md) ([RESULTS](01-qwen3-4b-l2-hallucination-rescue/outputs/RESULTS.md)) | Pre-release / calibration retrospective port | `FALSIFIED` | `Qwen/Qwen3-4B-Instruct-2507` (with `Qwen/Qwen3-8B` no-thinking probe) | Partial-credit rewards pushed short wrong refusals up sharply and failed to improve pair accuracy. |
| [02-qwen3-4b-sft-warmstart-binary-rlvr](02-qwen3-4b-sft-warmstart-binary-rlvr/STUDY.md) ([RESULTS](02-qwen3-4b-sft-warmstart-binary-rlvr/outputs/RESULTS.md)) | Pre-release / calibration retrospective port | `FALSIFIED` | `Qwen/Qwen3-4B-Instruct-2507` | Both scripted SFT warm-starts collapsed puzzle accuracy and raised parse errors; Phase 3 RLVR was skipped. |
| [03-qwen3-4b-5theory-binary-grpo](03-qwen3-4b-5theory-binary-grpo/STUDY.md) ([RESULTS](03-qwen3-4b-5theory-binary-grpo/outputs/RESULTS.md)) | Pre-release / calibration retrospective port | `FALSIFIED` | `Qwen/Qwen3-4B-Instruct-2507` | Aligned prompts raised the base model, but binary GRPO regressed target puzzles amid oversized graphs, easy-math saturation, and schema drift. |
| [04-qwen3-4b-evalmatched-existence-proof](04-qwen3-4b-evalmatched-existence-proof/STUDY.md) ([RESULTS](04-qwen3-4b-evalmatched-existence-proof/outputs/RESULTS.md)) | Pre-run frozen (`study-folio`) | `FALSIFIED` | `Qwen/Qwen3-4B-Instruct-2507` | Test-sized training and `Gate #0` improved pairs slightly, but bare-list witness errors broke `step_precedence` and exposed LoRA hot-swap undercounting. |
| [05-qwen3-4b-3theory-clean-schema](05-qwen3-4b-3theory-clean-schema/STUDY.md) ([RESULTS](05-qwen3-4b-3theory-clean-schema/outputs/RESULTS.md)) | Retrospective lock (`study-folio`) | `FALSIFIED` | `Qwen/Qwen3-4B-Instruct-2507` | Clean schemas saturated two theories zero-shot and cleared all five guard checks, but held-out `weighted_exclusion` fell under near-zero policy movement. |

Studies `01`-`05` are complete (all `FALSIFIED`). Study `06+` is reserved for a stronger or reasoning-native base model once compute is allocated.
