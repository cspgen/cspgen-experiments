# RLVR topic (`rlvr/`)

Tests whether mixing certified `cspgen` SAT/UNSAT twin puzzles with verifiable UNSAT certificates into reinforcement learning with verifiable rewards (RLVR) reduces feasibility hallucination and certificate bluffing without inducing over-refusal on solvable problems or out-of-distribution (OOD) benchmarks.

## Studies

| Study | Status | Verdict | Base model | Notes |
| --- | --- | --- | --- | --- |
| [01-qwen3-4b-l2-hallucination-rescue](01-qwen3-4b-l2-hallucination-rescue/STUDY.md) ([RESULTS](01-qwen3-4b-l2-hallucination-rescue/outputs/RESULTS.md)) | Pre-release / calibration retrospective port | `FALSIFIED` | `Qwen/Qwen3-4B-Instruct-2507` (with `Qwen/Qwen3-8B` no-think fallback probe) | Under shaped partial-credit rewards (`0.10` format + `0.20` sat + `0.70` proof), `false_unsat_rate` surged (`0.314` vs `0.176` control, `27/32` at `<=200` tokens) and `pair_accuracy` fell (`0.127` vs `0.137`). |

Studies `02`-`05` are queued for subsequent migration steps (one folder at a time, with independent review after each port). Study `06+` is reserved for a stronger or reasoning-native base model once compute is allocated.
