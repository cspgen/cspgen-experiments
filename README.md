# cspgen experiments

Experiments, formal proofs, and evaluation records for [cspgen](https://github.com/cspgen/cspgen). `cspgen` is a certified constraint-satisfaction puzzle generator, polynomial-time verifier, prose renderer, and RLVR/eval toolkit covering 8 dyadic theories and composed MacroDAG SAT/UNSAT twins. Precomputed exhaustive catalogs and datasets live in [cspgen-datasets](https://github.com/cspgen/cspgen-datasets).

## Bottom line

- **Reinforcement learning on small models has not shown transfer yet.** Five sequential studies on `Qwen/Qwen3-4B-Instruct-2507` all missed their pass gates (`FALSIFIED`). Together they isolated concrete failure modes: partial-credit refusal shortcuts, scripted fine-tuning collapse, witness-shape bleed, LoRA hot-swap undercounting compared with merged `bf16` evaluation, and near-zero policy movement on hard `weighted_exclusion` proofs. Prompt and schema fixes across prompt and stack revisions produced larger zero-shot gains on the base model than any of the five training runs.
- **Exact `pair_exclusion` prefiltering and MacroDAG calibration are machine-verified.** A Lean 4 formalization (`v4.36.0` + Mathlib, `0 sorry`) proves Csorba Theorem 3.1, Tiers 1-3 deadlock soundness, and MacroDAG fan-out calibration soundness, backing the exact polynomial-time s-t min-cut prefilter.
- **Public multi-tier receiver calibration** on the canonical 204-item suite (`--require-unsat-cert`) is queued as a fresh public-model study.

## Contents (migration in progress)

Topic directories are being populated one study at a time:

| Folder | What it holds | Status |
|---|---|---|
| `rlvr/` | Five RLVR hallucination-rescue studies (`01`-`05`) on `Qwen/Qwen3-4B-Instruct-2507`. Studies `01`-`03` are pre-release retrospective ports; `04` is pre-run frozen; `05` is retrospectively locked at packaging. All five are `FALSIFIED`; `06+` is queued for stronger or reasoning-native models. | Complete (`01`-`05` ported; `06+` queued) |
| `pair-exclusion-theory/` | Lean 4 formalization (`PairExclusion/`, `0 sorry`), claim-by-claim audit, and exact prefilter certification (`v1_tier1` vs `v3_three_tier` vs `csorba_mincut`). | Pending migration |
| `receiver-calibration/` | Fresh public-model blind receiver evaluation on the canonical 204-item L0/L2 suite (`--require-unsat-cert`). | Pending rerun |

Every `STUDY.md` starts with a short section called "In plain words". [TERMS.md](TERMS.md) defines the shared words used across studies.

A finished study is a snapshot. Its files stay as they are. If a locked file changes after freezing, the reason goes in `study.json["deviations"]` and renders under `Protocol Deviations` in `outputs/RESULTS.md`. Pre-release calibration studies (`rlvr/01`-`03`) and `rlvr/05` carry retrospective `study-folio` locks (`frozen_after_results: true`).

## Standing rules for new studies

- **Use contrastive SAT/UNSAT twins with proof checking.** Every instance is paired as a feasible (`SAT`) and threshold-minimal infeasible (`UNSAT`) twin graded deterministically in polynomial time (`--require-unsat-cert`).
- **Freeze before running.** Pre-register the question, frozen inputs, arms, and pass gates with `study-folio freeze` before running experiments.
- **Keep scoring deterministic and generated files read-only.** `score_study.py` is pure stdlib and must produce identical bytes across `PYTHONHASHSEED`s. Never hand-edit `outputs/score.json`, `outputs/RESULTS.md`, `manifest.lock.json`, `TOPICS_INDEX.md`, or `LINEAGE.md`.
- **Keep raw records and negative results canonical.** Save per-item records to `outputs/raw_results.json` and leave `FALSIFIED`, `FAIL`, and `INCONCLUSIVE` studies in their canonical directories.
- **Pin external dependencies.** Pin the `cspgen` release or commit SHA and exact model IDs in `study.json`. Do not vendor `cspgen` source code or commit multi-GB weights, raw rollout dumps, or `.lake/` caches to git.

## Repo docs

- [AGENTS.md](AGENTS.md) -- experiment hygiene, plain-language rule, and `study-folio` workflow.
- [TERMS.md](TERMS.md) -- shared glossary for domain, study, RLVR, and verdict terms.
- [PARAMETERS.md](PARAMETERS.md) -- canonical parameter taxonomy referenced by `study.json["parameters"]`.
- [OPEN_PROBLEMS.md](OPEN_PROBLEMS.md) -- open problems, untested items, and closed dead-end hypotheses.
- [reviewers/README.md](reviewers/README.md) -- tool-agnostic review prompts for checking plain-language summaries, reproducibility, claims, and study design.

## License

MIT. See [LICENSE](LICENSE).
