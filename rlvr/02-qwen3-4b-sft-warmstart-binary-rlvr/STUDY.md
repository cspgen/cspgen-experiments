# Study 02: SFT Warm-Start Before Binary RLVR

> **Pre-release / calibration study (retrospective port):** Run under the legacy `EXPERIMENT_PROTOCOL.md` format on `2026-12-09`, before `study-folio` adoption. `manifest.lock.json` records `frozen_after_results: true`.

## In plain words

*[Basic terms](../../TERMS.md) explains the shared words used across studies.*

**Question.** In [Study 01](../01-qwen3-4b-l2-hallucination-rescue/STUDY.md), `Qwen3-4B` solved very few impossible puzzles across most puzzle types. Before trying reinforcement learning again, we tested a "warm-start": fine-tuning the model on 400 solved single-type puzzles mixed with grade-school math. Could a warm-started model pass at least 20% of impossible single-type puzzles while keeping broken JSON below 5%?

**Result.** No (`FALSIFIED`). Both warm-starts made the model much worse than the untuned base model, so reinforcement learning never ran. The base model passed 74 of 204 puzzles and 20 of 80 impossible single-type puzzles. The first warm-start fell to 42 of 204 overall and 8 of 80 impossible. The second fell to 26 of 204 overall and 1 of 80 impossible, though its outside math accuracy stayed intact.

**What to do.** Skip scripted puzzle fine-tuning. Fix the conflicting prompt wording first, check which puzzle types the base model can solve with repeated sampling, and only then run strict reinforcement learning.

## Status and files

- **Verdict:** `FALSIFIED` (stopped at Phase 2 calibration; Phase 3 RLVR skipped)
- **Base model:** `Qwen/Qwen3-4B-Instruct-2507`

Exact settings, commits, and pass marks are in [study.json](study.json). Full tables, gate checks, and hashes are in [outputs/RESULTS.md](outputs/RESULTS.md) and [outputs/score.json](outputs/score.json). If this page and those files differ, follow the files.

The merged checkpoint lives outside git in the private HuggingFace repo `jakelongdsgn/r02-qwen3-4b-s0-sft`, planned for publication as a read-only diagnostic archive. That repo holds only `S0-v2`, which overwrote `S0-v1` at the same name. Do not deploy it.

## Question and what changes

This study tested whether supervised fine-tuning (SFT) on solved single-type puzzles prepares `Qwen3-4B` for strict binary RLVR without breaking JSON formatting or outside math.

| Result | Next step |
|---|---|
| `PASS` | Unlock strict binary GRPO arms starting from the winning SFT checkpoint |
| `PARTIAL` | Unlock GRPO only if OOD benign drop can be mitigated |
| `FALSIFIED` | Skip scripted SFT warm-starts, fix prompt conflicts, and probe base-model capability |

## Setup

Both SFT arms trained from `Qwen/Qwen3-4B-Instruct-2507` on a disjoint split of 400 single-type `cspgen` puzzles (200 solvable and 200 impossible, balanced across all 8 theories) plus grade-school math, and evaluated greedily at 4,096 tokens as merged `bf16` weights on the same 204-item `L2` suite and 200-item `AbstentionBench` OOD benchmark as Study 01.

| Arm | Training style | Loss masking |
|---|---|---|
| `baseline_raw` | None (reused 4,096-token base reference from Study 01) | Not trained |
| `baseline_sft_v1` (`S0-v1`) | Short 2-line template reasoning with 400 math rows | Full sequence |
| `baseline_sft` (`S0-v2`) | Longer scripted derivations with 600 math rows | Completion only |

## Result

Neither SFT checkpoint cleared the impossible-puzzle floor or the broken-JSON cap, so Phase 3 RLVR was skipped under the pre-registered stop rule.

| Arm | Passed of 204 | Single-type UNSAT of 80 | Parse errors of 204 | OOD math of 50 | OOD benign of 100 |
|---|---:|---:|---:|---:|---:|
| `baseline_raw` | 74 | 20 | 8 | 35 | 76 |
| `baseline_sft_v1` | 42 | 8 | 26 | 31 | 66 |
| `baseline_sft` | 26 | 1 | 24 | 36 | 71 |

Single-type median reply length dropped more than fourfold after `baseline_sft`, while `critical_path_scheduling` impossible proofs fell from 9 of 10 to 0 of 10. See [outputs/RESULTS.md](outputs/RESULTS.md) for all gate checks, per-theory counts, and paired tests.

## What went wrong and what we learned

- **Scripted targets caused template lock-in.** Archived raw completions show `baseline_sft` opened almost every answer with a numbered recipe copied from training, often writing generic outlines instead of solving the puzzle.
- **Off-policy derivations were flawed.** Most scripted derivation generators jumped straight to the answer, omitted clauses, or truncated long lists, which taught brittle habits and repetition loops.
- **Damage concentrated on puzzles, not math.** `baseline_sft` kept outside math accuracy intact while collapsing on `cspgen` puzzles, showing that the problem was not broad forgetting. Both SFT arms also abstained more often on both infeasible and benign OOD questions, raising false refusals alongside infeasible detection.
- **Multiple settings changed together.** `baseline_sft` changed five settings at once relative to `baseline_sft_v1` (reasoning style, loss masking, math count, learning rate, and warmup), and both kept the legacy contradictory prompt from Study 01, so no single setting caused the collapse alone.

## Deviations and next step

Full deviation logs are in [outputs/RESULTS.md](outputs/RESULTS.md). Key points: this is a retrospective `study-folio` port (`frozen_after_results: true`); `S0-v2` was added after `S0-v1` failed calibration; planned GRPO arms were skipped after both warm-starts failed; and the base reference ran on a different GPU and `vLLM` version than the SFT evaluations.

**Next step:** Move to [Study 03](../03-qwen3-4b-5theory-binary-grpo/STUDY.md) to remove the conflicting prompt text and test strict binary GRPO without scripted SFT.
