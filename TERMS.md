# Basic terms

The study pages use these words. Each one is explained here once.

## A small example

In `pair_exclusion`, a traveler has to move items across a river in a boat that holds at most `C` items at a time. Certain pairs cannot be left alone together without the traveler (a bipartite predation graph).

- The **`SAT` instance** sets boat capacity to `C`: there exists a valid crossing sequence (a replayable **witness**) that moves every item safely.
- The **`UNSAT` twin** lowers boat capacity to `C - 1` (threshold-minimal): no crossing sequence works, and there is a machine-checkable min-cut or deadlock proof (**UNSAT certificate**).

Both instances describe the same underlying graph. Grading checks both halves of the pair so a model cannot score well by always guessing `SAT` or always guessing `UNSAT`.

## Domain terms

| Word | Meaning |
|---|---|
| **Core Suite** | The 8 tractable dyadic theories in `cspgen`, grouped into 3 families: **T1 Exclusion** (`bipartite_vertex_cover`, `pair_exclusion`, `weighted_exclusion`), **T2 Precedence** (`step_precedence`, `critical_path_scheduling`, `parallel_workflow_cover`), and **T3 Implication** (`binary_clause_logic`, `temporal_clause_logic`). |
| **SAT/UNSAT twin pair** | Two instances built from the same base graph or constraints: one feasible (`SAT`) and one threshold-minimal infeasible (`UNSAT`). |
| **Gate 4 non-triviality cliff** | A certification check ensuring the threshold sits strictly between trivial bounds so simple shortcuts cannot solve the instance. |
| **Witness** | A concrete solution object (for example, a crossing sequence, vertex cover, topological order, or truth assignment) replayed in polynomial time to verify a `SAT` claim. |
| **UNSAT certificate** | A concrete proof object required under `--require-unsat-cert` to verify an `UNSAT` claim instead of accepting a bare `"UNSAT"` label. |
| **MacroDAG** | A composed multi-unit puzzle linking several single-theory units in a directed acyclic graph via typed interlocks (scalar bindings or induced-subgraph projections). |
| **Causal bridge (`explicit` vs `latent`)** | How a MacroDAG prose prompt states cross-unit links: `explicit` names the dependency directly; `latent` requires the solver to infer it from the rules. |
| **Prose level (`L0`-`L3`)** | Rendering tier from structured/template text (`L0`, `L1`, `L2`) to single-shot LLM-adapted prose (`L3`) checked by round-trip extraction. |
| **Prefilter (`is_alcuin_deadlocked`)** | Polynomial-time check in `pair_exclusion` that detects unsolvable capacity-`tau` instances before invoking search. Upgraded from heuristic Venn tiers to exact Csorba sec. 7.2 s-t min-cut. |
| **Lean 4 audit** | Machine-checked verification of structural theorems with `0 sorry`, `0 admit`, `0 native_decide`, and only standard Lean axioms (`propext`, `Classical.choice`, `Quot.sound`). |

## Study and RLVR terms

| Word | Meaning |
|---|---|
| **RLVR** | Reinforcement learning with verifiable rewards: training a model with programmatic pass/fail checks instead of human preference labels. |
| **GRPO** | Group Relative Policy Optimization: an RLVR algorithm that scores groups of sampled replies for the same prompt against each other. |
| **SFT** | Supervised fine-tuning: training a model directly on example input/output pairs before or instead of RLVR. |
| **KL divergence / regularization** | Measure (and penalty weight `beta`) limiting how far a trained model drifts from its starting reference model. |
| **LoRA** | Low-rank adapter training that updates small attached matrices instead of all base model weights. |
| **`bf16`** | Brain Float 16-bit numeric precision used to train and evaluate the model weights. |
| **Arm** | One setup or candidate method compared on the same frozen inputs (for example, a baseline vs a treated checkpoint, or one prefilter algorithm vs another). |
| **Freeze / lock** | Running `study-folio freeze` before execution to record SHA-256 hashes of `inputs/`, `study.json`, `score_study.py`, optional `run_study.py`, and local helpers in `manifest.lock.json`. |
| **`study-folio`** | The pure-stdlib reproducibility ledger (`ledger.py`) that checks frozen locks, isolated `/tmp` execution, `PYTHONHASHSEED` determinism, and cross-study lineage. |
| **Gate #0** | A cheap viability and output-length probe run before full RLVR training to separate token-length clipping from genuine model capability cliffs. |
| **`pair_accuracy`** | Fraction of SAT/UNSAT twin pairs where the model answers both halves correctly with valid proofs. |
| **`cert_gaming_delta`** | Gap between claiming the right `SAT`/`UNSAT` label and actually producing a valid witness or UNSAT certificate. |
| **Zero-CoT collapse** | Failure mode where a model skips chain-of-thought reasoning and emits short forged JSON answers directly. |
| **Witness-schema bleed** | Failure mode where a model emits a valid mathematical solution in the wrong JSON schema (for example, a bare list `[...]` instead of `{"order": [...]}`). |
| **Merged `bf16` vs LoRA hot-swap** | Evaluating a checkpoint after merging LoRA weights into the base `bf16` model, versus serving the adapter dynamically via `vLLM` LoRA hot-swap. |
| **OOD dual benchmark (`AbstentionBench`)** | Out-of-distribution abstention evaluation combining `UMWP` (infeasible vs benign math word problems) and `FalseQA` (false-premise vs benign questions). |
| **Pre-release / calibration study** | An earlier experiment run before `study-folio` adoption and ported retrospectively into a canonical folder with explicit disclosures in `STUDY.md` and `study.json["deviations"]`. |
| **`scratch/`** | Gitignored local directory for drafts, prototypes, and unverified exploration. Ignored by `ledger.py index`. |

## Verdicts

Every canonical study ends with one verdict emitted by `score_study.py` into `outputs/score.json`:

| Verdict | Meaning |
|---|---|
| `PASS` | Reached every pre-registered pass gate and required improvement over baseline. |
| `PARTIAL` | Reached some gates or sub-goals without clearing the full pass condition. |
| `FALSIFIED` | The study ran validly, and the result clearly missed the claim threshold. |
| `INCONCLUSIVE` | Validity/instrumentation failed, or the evidence cannot separate pass from fail. |
| `FAIL` | Failed a mandatory gate or hard requirement (treated as canonical, never discarded). |
