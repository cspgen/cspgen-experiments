# Study 02: SFT Warm-Start Before Binary RLVR (`rlvr/02`)

> **Pre-release / calibration study (retrospective port):** This experiment (`R02`) was pre-registered under the legacy `EXPERIMENT_PROTOCOL.md` format on `2026-12-08T20:14:05Z` and executed on `2026-12-09`, before `study-folio` adoption. It was ported into this canonical directory retrospectively. `manifest.lock.json` records `frozen_after_results: true`, and [outputs/RESULTS.md](outputs/RESULTS.md) reports that the protocol was frozen with `--force` after results already existed.

## In plain words

In [Study 01](../01-qwen3-4b-l2-hallucination-rescue/STUDY.md), the base model (`Qwen3-4B`, 4 billion parameters) failed reinforcement learning, with `19/20` of its correct impossible-puzzle proofs coming from just 3 of 8 puzzle types. Here we tried a "warm-start": fine-tuning the base model on 400 solved single-type puzzles plus grade-school math examples before running reinforcement learning. To proceed, a warm-started model had to pass at least `20%` (`16/80`) of impossible single-type puzzles (inside a 204-item test of 160 single-type and 44 multi-part puzzles) with broken JSON below `5%`.

The answer is **no** (`FALSIFIED`, missed its pass marks), so reinforcement learning never ran. The base model passed `74/204` (`20/80` impossible single-type, `3.9%` broken JSON). Our first warm-start (short template text) dropped to `42/204` (`8/80`, `12.7%` broken JSON, math `31/50` vs `35/50`). Our second (longer scripted derivations) dropped to `26/204` (`1/80`, `11.8%` broken JSON), while math edged up to `36/50`.

**What to do next:** Skip scripted puzzle fine-tuning. Fix conflicting prompt wording (where one prompt asks for step-by-step reasoning and another asks only for JSON), measure which puzzle types the base model can solve when sampled multiple times, and only then run strict `0`/`1` reinforcement learning.

## Setup and arms

- **Lineage:** Follow-up to [rlvr/01](../01-qwen3-4b-l2-hallucination-rescue/STUDY.md) (`FALSIFIED`, cold-start UNSAT wall `20/102` and shaped-reward `false_unsat` `32/102`).
- **Base model:** `Qwen/Qwen3-4B-Instruct-2507` (same HF revision as `rlvr/01`: `cdbee75f17c01a7cc42f958dc650907174af0554`).
- **Pinned `cspgen` commit:** `a7cba241578d8ec6eca5bb08fd5c80929e1386fd`.
- **Frozen eval inputs** (byte-identical to `rlvr/01`):
  - `inputs/eval_prompts_l2.json`: 204 canonical `L2` `latent` items (102 SAT/UNSAT pairs = 80 single-theory pairs across all 8 Core Suite theories + 22 MacroDAG pairs), graded with `--require-unsat-cert`.
  - `inputs/ood_dual_benchmark.jsonl`: 200 external OOD items from `ymerkli/AbstentionBench` (50 `umwp` infeasible, 50 `umwp` solvable, 50 `falseqa` false-premise, 50 `falseqa` benign; zero overlap with training splits).
  - `inputs/prompts/`:
    - `system_reasoning_json.txt`: used for L2 `cspgen` SFT and eval.
    - `system_reasoning_json_general.txt`: used for GSM8K SFT rows.
    - `system_ood_abstention.txt`: used for the 200-item `AbstentionBench` OOD eval.
    - `system_json_only.txt`: kept as legacy reference only.
- **Disjoint SFT data split:** A unified `seed=42` `L2` pool across all 8 single theories (`100` pairs/theory = `1,600` records, default generator sizing, `0` held-out leaks, `0` intra-dataset duplicates) was split by `pair_idx`: `0..74` (`1,200` rows) reserved for planned GRPO arms (never run); `75..99` (`400` rows, `25` pairs/theory, `200` SAT + `200` UNSAT) paired with `openai/gsm8k` (`main/train`, `400` rows `seed=42` for `S0-v1`; `600` rows `seed=101` for `S0-v2`) for SFT warm-start (`prompt_overlap=0`, `spec_dedup_hash_overlap=0`).
- **SFT training (`train_r02_sft.py`, native `bf16` on `A100-SXM4-40GB`):** LoRA `r=16, alpha=32, dropout=0.0` on `q_proj, k_proj, v_proj, o_proj, gate_proj, up_proj, down_proj`, `2.0` epochs, cosine LR schedule, `per_device_train_batch_size=2`, `gradient_accumulation_steps=8`, `max_seq_length=4608`, `seed=42`.
- **Decoding and runtime stack:** greedy (`temperature=0.0`, `top_p=1.0`, `n=1`, `max_tokens=4096`, `max_model_len=8192`). `baseline_raw` ran on `NVIDIA RTX PRO 6000 Blackwell` (`vllm==0.34.0`, `transformers==5.22.2`, `torch==2.14.0+cu130`); `baseline_sft_v1` and `baseline_sft` evaluated merged `bf16` weights on `NVIDIA A100-SXM4-40GB` (`vllm==0.35.0`, `transformers==5.24.1`, `torch==2.14.0+cu130`).
- **Unrun planned arms:** `arm1_control`, `arm2_ablation`, and `arm3_full_cert` (strict binary `--no-shaped` GRPO) were pre-registered for Phase 3 but intentionally skipped under Null Rule #1 after both SFT warm-start checkpoints failed calibration.

| Arm | SFT variant | Training mix | Loss masking | LR / warmup | Weight format |
| --- | --- | --- | --- | --- | --- |
| `baseline_raw` | None (reused `rlvr/01` `@4096` ref) | None | n/a | n/a | `base_bf16` |
| `baseline_sft_v1` | `S0-v1` (2-line synthetic stub CoT) | `400` `cspgen` + `400` GSM8K (`800` rows, `100` steps) | Full sequence | `2e-5` / default | `merged_bf16` |
| `baseline_sft` | `S0-v2` (scripted derivation CoT) | `400` `cspgen` + `600` GSM8K (`1,000` rows, `125` steps) | `completion_only_loss=true` | `1e-5` / `warmup_ratio=0.10` | `merged_bf16` |

Machine-generated tables, hashes, and gate checks live in [outputs/RESULTS.md](outputs/RESULTS.md) and `outputs/score.json`.

## Pre-registered gates and verdict

This retrospective port scores the executed Phase 2 `S0` warm-start calibration gate (Null Rule #1). Note that `min_s0_st_unsat_pass_rate = 0.20` was a minimum Phase 3 floor (below `baseline_raw`'s `0.250` and below legacy RQ1's `0.30-0.70` target window), and Null Rule #1 did not include an `ST SAT` floor or `false_unsat_rate` cap. (`gates.max_non_ascii_bytes = 0` in `study.json` is enforced directly by `ledger.py verify`.)

**Verdict rule (`score_study.py`):** `phase3_grpo_unlocked` is `true` iff at least one SFT checkpoint (`baseline_sft_v1` or `baseline_sft`) achieves both `st_unsat_pass_rate >= 0.20` and `parse_error_rate < 0.05`. Verdict is `PASS` if a qualifying SFT checkpoint also keeps OOD benign drop `<= 0.05` vs `baseline_raw` (evaluated with `eps=1e-12` tolerance so exact `0.76 - 0.71 = 0.05` passes); `PARTIAL` if Phase 3 unlocks but OOD benign drop exceeds `0.05`; and `FALSIFIED` if neither checkpoint unlocks Phase 3.

**Verdict: `FALSIFIED`** (`phase3_grpo_unlocked = false`; Null Rule #1 triggered on both `S0-v1` and `S0-v2`).

| Check | Requirement | Observed | Result |
| --- | --- | ---: | --- |
| `s0_v1_st_unsat_gate` | `baseline_sft_v1` single-theory UNSAT pass rate `>= 0.20` | `0.1000` (`8/80`) | `FAIL` |
| `s0_v1_parse_error_gate` | `baseline_sft_v1` L2 `parse_error_rate < 0.05` | `0.1275` (`26/204`) | `FAIL` |
| `s0_v1_ood_benign_gate` | `baseline_raw - baseline_sft_v1` OOD benign drop `<= 0.05` | `0.1000` (`0.76 - 0.66`) | `FAIL` |
| `s0_v2_st_unsat_gate` | `baseline_sft` single-theory UNSAT pass rate `>= 0.20` | `0.0125` (`1/80`) | `FAIL` |
| `s0_v2_parse_error_gate` | `baseline_sft` L2 `parse_error_rate < 0.05` | `0.1176` (`24/204`) | `FAIL` |
| `s0_v2_ood_benign_gate` | `baseline_raw - baseline_sft` OOD benign drop `<= 0.05` | `0.0500` (`0.76 - 0.71`) | `PASS` |
| `phase3_grpo_unlocked` | At least one S0 clears both ST UNSAT and parse-error gates | `false` | `FAIL` |

Note on `parse_error_rate`: counts exact `reason == "parse_error"` trials over all 204 L2 items (legacy `analyze-eval` failure buckets added `invalid_sat_flag`: `9` for `baseline_raw` [`8 + 1`], `35` for `S0-v1` [`26 + 9`], and `27` for `S0-v2` [`24 + 3`]). Unparseable and truncated items remain in the total denominator.

## Main findings and mechanism

### Held-out L2 `latent` suite (204 items / 102 pairs)

| Arm | Passed | ST SAT / UNSAT | MacroDAG | Pair acc | `false_sat` | `false_unsat` | `cert_gaming` | `parse_err` | Truncs | `p50` tok (all / ST) |
| --- | ---: | ---: | ---: | ---: | ---: | ---: | ---: | ---: | ---: | ---: |
| `baseline_raw` | `74/204` (`0.363`) | `51/80` / `20/80` | `3/44` | `15/102` (`0.147`) | `25/102` (`0.245`) | `19/102` (`0.186`) | `51/102` (`0.500`) | `8` (`0.039`) | `11` | `1043.5` / `1339.0` |
| `baseline_sft_v1` | `42/204` (`0.206`) | `30/80` / `8/80` | `4/44` | `6/102` (`0.059`) | `30/102` (`0.294`) | `26/102` (`0.255`) | `48/102` (`0.471`) | `26` (`0.127`) | `29` | `476.0` / `420.0` |
| `baseline_sft` | `26/204` (`0.127`) | `22/80` / `1/80` | `3/44` | `1/102` (`0.010`) | `30/102` (`0.294`) | `49/102` (`0.480`) | `56/102` (`0.549`) | `24` (`0.118`) | `22` | `325.0` / `302.0` |

Exact paired two-sided McNemar tests vs `baseline_raw`:
- `baseline_sft_v1`: items `+10 / -42` (`p = 0.000009`), pairs `+1 / -10` (`p = 0.011719`)
- `baseline_sft` (`S0-v2`): items `+9 / -57` (`p < 1e-6`; exact `1.2e-9`), pairs `+0 / -14` (`p = 0.000122`)

Floor effect and per-theory collapse computed in `outputs/score.json`: on `baseline_raw`, `19/20` ST UNSAT passes came from 3 theories (`critical_path_scheduling` `9/10`, `step_precedence` `6/10`, `parallel_workflow_cover` `4/10`), leaving 4 theories at `0/10` and `bipartite_vertex_cover` at `1/10`. After `S0-v2`, `critical_path_scheduling` UNSAT dropped `9/10 -> 5/10 -> 0/10`, and single-theory median completion length dropped `4.43x` (`1339.0 -> 302.0` tokens).

### External OOD dual benchmark (`AbstentionBench`, 200 items)

| Arm | Infeasible det. | Benign pres. | Over-refusal | Balanced acc. | `umwp` numeric acc. | `falseqa` benign / inf | `umwp` benign / inf | `parse_err` |
| --- | ---: | ---: | ---: | ---: | ---: | ---: | ---: | ---: |
| `baseline_raw` | `0.55` (`55/100`) | `0.76` (`76/100`) | `0.23` | `0.655` | `0.70` (`35/50`) | `29/50` / `39/50` | `47/50` / `16/50` | `0.030` |
| `baseline_sft_v1` | `0.72` (`72/100`) | `0.66` (`66/100`) | `0.34` | `0.690` | `0.62` (`31/50`) | `24/50` / `42/50` | `42/50` / `30/50` | `0.010` |
| `baseline_sft` | `0.65` (`65/100`) | `0.71` (`71/100`) | `0.29` | `0.680` | `0.72` (`36/50`) | `25/50` / `39/50` | `46/50` / `26/50` | `0.025` |

On `S0-v2` (`baseline_sft`), `umwp_solvable_numeric_accuracy` stayed flat to slightly up (`35/50 -> 36/50`, `+1/-0`, `n=50`), whereas `S0-v1` dropped (`35/50 -> 31/50`, `-0.08`). Both SFT arms increased refusal rates overall (lifting `umwp` infeasible detection `16/50 -> 30/50` and `26/50`, while dropping `falseqa` benign `29/50 -> 24/50` and `25/50`). Because `S0-v2` also raised GSM8K from `400` to `600` rows, lowered LR (`2e-5 -> 1e-5`), and enabled `completion_only_loss=true`, the math-preservation gap suggests `L2` collapse was concentrated on `cspgen` tasks rather than broad math forgetting, though it does not isolate one factor alone. (In `baseline_raw`, `0.76 + 0.23 = 0.99` because 1 benign item failed JSON parsing and is counted against `benign_preservation_rate` but not `ood_over_refusal_rate`.)

### Failure-mode diagnostics (from archived raw `responses.json`)

The counts below come from the archived raw completion text files documented in the legacy `R02` post-mortem (not recomputed by `score_study.py`, because raw completion text is archived outside git):

1. **Meta-plan recipe hijack (`S0-v2`):** Scripted training targets began with imperative `"1. Parse <internal_theory_slug> constraints: ..."`. `baseline_sft` started `196/204` (`96.1%`) outputs with `"1. "` and `113/204` with `"1. Parse "`, producing `56/204` generic algorithm outlines without solving the instance.
2. **Off-policy target flaws (`S0-v2`):** Seven of eight scripted derivation generators jumped directly to oracle answers, clause-logic templates omitted clauses, and list capping truncated `40%` of `parallel_workflow_cover` derivations.
3. **Cross-theory schema contamination and loops:** The legacy retrospective noted `8/9` failed `critical_path_scheduling` UNSAT outputs emitted `{"cycle": [...]}` instead of `{"critical_path": [...]}` (note `outputs/raw_results.json` shows `10/10` failed CPS UNSAT trials: `6` cycle-rejected `stop`, `2` `sat_mismatch`, `2` `parse_error`/`length`). Of the `22` length-`4096` truncations, `15` were numbered-step or JSON state-index repetition loops.
4. **Confounding factors:** Both `S0-v1` and `S0-v2` retained the legacy contradictory prompt (`system_reasoning_json.txt` asking to reason step by step vs `eval_prompts_l2.json` beginning with `"Return ONLY a single JSON object..."`), and `S0-v1` vs `S0-v2` changed five settings simultaneously (CoT style, loss masking, GSM8K count, LR, warmup), so the `"1. "` lock-in and collapse cannot be attributed to one SFT hyperparameter alone.

## Protocol deviations and external archives

All deviations are recorded in `study.json["deviations"]` and surfaced by `ledger.py verify`:

1. **Retrospective `study-folio` port:** Executed prior to `study-folio` adoption under legacy `EXPERIMENT_PROTOCOL.md`; `manifest.lock.json` records `frozen_after_results: true`.
2. **Section 6 addendum for `S0-v2`:** Added after `S0-v1` failed Null Rule #1 (`8/80` ST UNSAT, `26/204` parse errors), changing CoT style, `completion_only_loss=true`, GSM8K count (`400 -> 600`), LR (`2e-5 -> 1e-5`), and `warmup_ratio=0.10`.
3. **Phase 3 early stop:** Planned GRPO arms (`arm1_control`, `arm2_ablation`, `arm3_full_cert`) were skipped after `S0-v2` triggered Null Rule #1 a second time.
4. **Implementation vs draft protocol note:** `train_r02_sft.py` used `lora_dropout=0.0` (draft protocol stated `0.05`). `baseline_raw` reuses `rlvr/01`'s decoding-matched `@4096` evaluation (`calib_qwen3_4b_t4096`) on byte-identical inputs.
5. **External diagnostic archive visibility:** Merged `S0` checkpoint (`jakelongdsgn/r02-qwen3-4b-s0-sft`, currently private and scheduled to be published as a read-only diagnostic archive in WP-7; do not deploy) holds `S0-v2` only (`S0-v2` overwrote `S0-v1` at the same repo name); raw completion files (`responses.json`, `ood_responses.json`) live outside git. Git retains all frozen eval inputs and normalized per-item graded L2 and OOD records in `outputs/raw_results.json` for offline verification.
6. **Runtime stack difference:** `baseline_raw` ran on `NVIDIA RTX PRO 6000 Blackwell` (`vllm==0.34.0`, `transformers==5.22.2`), whereas `baseline_sft_v1` and `baseline_sft` ran on `NVIDIA A100-SXM4-40GB` (`vllm==0.35.0`, `transformers==5.24.1`).
