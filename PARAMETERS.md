# Parameters for cspgen experiments

A parameter is something a study sets before a run. This is a menu, not a form: **pick the parameters that matter for the question and state those.** Reference these names in `study.json["parameters"]` with `"names_from": "PARAMETERS.md"` so different studies use the same word for the same thing.

What a study counts afterward is a **measure**, not a parameter. Measures are listed at the end.

## 1. Instance and corpus

| Name | Meaning | Example values |
|---|---|---|
| `theory_set` | Which Core Suite theories are included | All 8 theories; 4-theory subset (`critical_path_scheduling`, `parallel_workflow_cover`, `step_precedence`, `weighted_exclusion`); `pair_exclusion` only |
| `macro_dag_motifs` | Which composed MacroDAG shapes are included | `none`; 9-motif suite (22 twin pairs) |
| `graph_size_profile` | Target node/edge scale relative to eval | `eval_matched`; `default_generator`; explicit `n`/`tau` range |
| `twin_pairing` | Whether items come in contrastive SAT/UNSAT twins | `paired` (1 SAT + 1 threshold-minimal UNSAT); `unpaired` |
| `gate4_cliff` | Whether Gate 4 non-triviality bounds are enforced | `enforced` (`L_triv < theta < U_triv`); `disabled` |
| `seed` | Random seed controlling instance generation and splits | `42`; list of seeds |
| `cspgen_ref` | Pinned `cspgen` release tag or git commit SHA | commit SHA (never vendor source code) |

## 2. Prose and prompting

| Name | Meaning | Example values |
|---|---|---|
| `prose_level` | Rendering tier from structured text to adapted prose | `L0`, `L1`, `L2`, `L3` |
| `bridge_mode` | How MacroDAG cross-unit links are stated | `explicit`, `latent`, `not_applicable` |
| `theme` | Narrative skin applied to entities and rules | `unthemed`, `river`, 24-theme mix |
| `prompt_alignment` | Whether System and User instructions agree on CoT vs JSON | `option_b_aligned`, `legacy_contradictory` |
| `schema_version` | Output witness/UNSAT JSON schema revision | `tier0_clean_snake_case`, `legacy_mixed` |

## 3. Verifier and reward

| Name | Meaning | Example values |
|---|---|---|
| `require_unsat_cert` | Whether `UNSAT` claims require a verifiable proof object | `true`, `false` |
| `reward_shape` | RLVR reward formula | `binary_0_1` (`--no-shaped`); `shaped_01_02_07` |
| `ood_benchmark` | External out-of-distribution check suite | `abstention_bench_200` (50x4 UMWP/FalseQA); `none` |

## 4. Model and decoding

| Name | Meaning | Example values |
|---|---|---|
| `base_model` | Exact public model ID under test | `Qwen/Qwen3-4B-Instruct-2507`; `Qwen/Qwen3-8B` |
| `thinking_mode` | Whether native reasoning/thinking tokens are enabled | `enabled`, `disabled`, `instruct_cot` |
| `weight_format` | How trained adapter weights are served for eval | `merged_bf16`, `vllm_lora_hotswap`, `base_bf16` |
| `decoding` | Sampling configuration | `greedy` (`T=0`); `stochastic` (`n=16, T=0.7`) |
| `max_new_tokens` | Generation token budget per item | `2048`, `4096`, `6144`, `8192` |

## 5. Training (RLVR / SFT)

| Name | Meaning | Example values |
|---|---|---|
| `algorithm` | Training method | `grpo`, `sft`, `none` (eval only) |
| `dataset_mix` | Share of training rows by source | `15% cspgen / 85% GSM8K`; `80% cspgen / 20% GSM8K`; `70% weighted_exclusion / 20% critical_path_scheduling+step_precedence / 10% GSM8K` |
| `group_size` | GRPO rollouts per prompt (`G`) | `4`, `8` |
| `kl_beta` | KL penalty weight (`beta`) | `0.01`, `0.02`, `0.04`, `0.08` |
| `learning_rate` | Optimizer learning rate | `5e-6`, `1e-5`, `2e-5` |
| `lora_config` | LoRA rank and alpha | `r=16, alpha=32`; `r=32, alpha=64` |
| `steps` | Total optimizer steps | `125`, `150`, `250` |
| `canary_step` | Early merged-weight checkpoint gate | `25`, `none` |

## 6. Prefilter and formal verification

| Name | Meaning | Example values |
|---|---|---|
| `prefilter_variant` | Deadlock prefilter algorithm under test | `v1_tier1`, `v3_three_tier`, `csorba_mincut` |
| `catalog_range` | Graph sizes or 8-vector scope checked | `annotated_n4..10` (7,037 `tau >= 1` graphs); `e38_n11..15` (114,915 vectors) |
| `lean_toolchain` | Exact Lean 4 version used to check proofs | `leanprover/lean4:v4.36.0` |

## Not parameters: measures

| Measure | Meaning |
|---|---|
| `pass_rate` | Fraction of items passing full deterministic verification |
| `pair_accuracy` | Fraction of SAT/UNSAT twin pairs with both halves correct |
| `false_sat_rate` | Fraction of `UNSAT` items falsely answered `SAT` |
| `false_unsat_rate` | Fraction of `SAT` items falsely answered `UNSAT` |
| `cert_gaming_delta` | Fraction of `UNSAT` items where the model predicted `SAT=false` but failed or omitted the required UNSAT certificate |
| `parse_error_rate` | Fraction of responses failing JSON/schema extraction |
| `zero_cot_rate` | Fraction of responses skipping reasoning and emitting short bare JSON |
| `witness_bleed_rate` | Fraction of mathematically valid witnesses rejected for wrong schema shape |
| `ood_balanced_acc` | Balanced accuracy on OOD infeasible vs benign pairs |
| `ood_benign_acc` | Accuracy on OOD benign (solvable / valid-premise) items |
| `umwp_num_acc` | Numeric answer accuracy on solvable `UMWP` items |
| `macrodag_yield_ratio` | Observed MacroDAG pass rate divided by independent single-theory product expectation `p^k` |
| `mean_completion_tokens` | Average generated output tokens per item |
| `kl_divergence` | Policy KL movement relative to reference model during RLVR |
| `fp_count` / `fn_count` | False positives and false negatives of a deadlock prefilter |
| `mcnemar_p` | Exact paired McNemar p-value comparing two arms on identical items |

## Tips

- Vary one or two parameters at a time so failures stay interpretable.
- Run Gate #0 (length and viability) before full RLVR training runs.
- Evaluate merged `bf16` weights at final checkpoints, not only LoRA hot-swap.
- Record only the parameters that affect or explain the result. Leave irrelevant sections out of `study.json`.
