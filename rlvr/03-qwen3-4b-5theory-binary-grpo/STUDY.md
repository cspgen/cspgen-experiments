# Study 03: 5-Theory Scoped Strict-Binary GRPO (`rlvr/03`)

> **Pre-release / calibration study (retrospective port):** This experiment (`R03`) was pre-registered under the legacy `EXPERIMENT_PROTOCOL.md` format on `2026-12-13T18:13:41Z` and executed between `2026-12-14` and `2026-12-15`, before `study-folio` adoption. It was ported into this canonical directory retrospectively. `manifest.lock.json` records `frozen_after_results: true`, and [outputs/RESULTS.md](outputs/RESULTS.md) reports that the protocol was frozen with `--force` after results already existed.

## In plain words

After [Study 02](../02-qwen3-4b-sft-warmstart-binary-rlvr/STUDY.md), fixing conflicting prompt text lifted `Qwen3-4B` from `74/204` to `87/204` across all 8 puzzle types with no training. Repeated sampling tests then left 5 usable single-type puzzles. We asked whether strict `0`/`1` reinforcement learning on 15% those 5 types and 85% grade-school math could gain `+10` points on paired accuracy (both halves of a puzzle right) and impossible-puzzle proofs, cut bad-proof guesses, and keep length-cutoff parse errors below `5%`.

The answer is **no** (`FALSIFIED`, missed its pass marks), so matched control runs were skipped. On the 5 target types, pass rate fell (`62/100` to `55/100`), paired accuracy fell (`17/50` to `12/50`), impossible-puzzle pass fell (`21/50` to `18/50`), bad-proof guesses moved `23/50` to `22/50`, and overall cutoff parse errors rose (`24/204` to `27/204`). Outside math/trick-question tests held steady (infeasible `55->56/100`, benign `76->78/100`, math `35/50`). One smaller type improved (`15/20` to `19/20`); another used the wrong JSON field shape (`15/20` to `8/20`).

**What to do next:** Match training puzzle sizes to test sizes, train mostly on puzzles rather than easy math, tighten witness-shape hints, and check output length first.

## Setup and arms

- **Lineage:** Follow-up to [rlvr/02](../02-qwen3-4b-sft-warmstart-binary-rlvr/STUDY.md) (`FALSIFIED`, both synthetic SFT warm-starts failed calibration). Between `rlvr/02` and `rlvr/03`, an offline prompt/schema alignment (`Option B`: removing the `"Return ONLY a single JSON object..."` user contradiction and clarifying `weighted_exclusion`'s UNSAT hint) lifted frozen `Qwen3-4B-Instruct-2507` from `74/204` (`0.363`) to `87/204` (`0.426`, McNemar `p=0.0351`). A stochastic `pass@8`/`pass@16` (`T=0.7`, `n=16`, 50 hard UNSAT items) probe found `6/8` single theories cleared UNSAT `pass@8 >= 0.25`; `pair_exclusion` was excluded due to `0/10` SAT greedy and `46.9%` UNSAT length truncation, leaving 5 training theories.
- **Base model:** `Qwen/Qwen3-4B-Instruct-2507` (HF revision `cdbee75f17c01a7cc42f958dc650907174af0554`).
- **Pinned `cspgen` commit:** `7dcfd4ef16683dbfc74e7bad4f6a1a3f22eeab81`.
- **Frozen eval inputs:**
  - `inputs/eval_prompts_l2.json`: 204 canonical `L2` `latent` items under Option-B `reasoning_json` prompts (102 SAT/UNSAT pairs: `id_5theory` = `100` items / `50` pairs across `critical_path_scheduling`, `step_precedence`, `parallel_workflow_cover`, `weighted_exclusion`, `bipartite_vertex_cover`; `ood_3theory` = `60` items / `30` pairs across `binary_clause_logic`, `temporal_clause_logic`, `pair_exclusion`; `ood_macro_dag` = `44` items / `22` pairs), graded with `--require-unsat-cert`.
  - `inputs/ood_dual_benchmark.jsonl`: 200 external OOD items from `ymerkli/AbstentionBench` (50 `umwp` infeasible, 50 `umwp` solvable, 50 `falseqa` false-premise, 50 `falseqa` benign; byte-identical to `rlvr/01` and `rlvr/02`, zero overlap with training rows).
  - `inputs/prompts/`: `system_reasoning_json.txt` (L2 `cspgen` train/eval), `system_reasoning_json_general.txt` (GSM8K train), `system_ood_abstention.txt` (`AbstentionBench` OOD eval), `system_json_only.txt` (legacy reference only).
- **Training mix (`4,000` rows, `seed=42`, `arm3_full_cert`):** `600` 5-theory `L2` `latent` `cspgen` rows (`60` pairs/theory x `5`, default generator sizing, `--require-unsat-cert`, `0` held-out leaks, `0` duplicates, `600/600` oracle verified) + `3,400` `openai/gsm8k` (`main/train`, `seed=42`) rows (`15%` / `85%`).
- **Reward function:** Symmetric strict binary (`--no-shaped`: `1.0` iff fully verified, else `0.0` on both `cspgen` and `general:gsm8k`; zero partial credit).
- **GRPO training (`train_r01_grpo.py`, `NVIDIA A100-SXM4-40GB`, native `bf16`):** `--use-vllm` colocate (`vllm==0.34.0`, `transformers==5.22.2`, `trl==1.20.0`, `peft==0.22.0`, `torch==2.14.0+cu130`), LoRA `r=16, alpha=32, dropout=0.0` on `q_proj, k_proj, v_proj, o_proj, gate_proj, up_proj, down_proj`, `max_steps=250`, `save_steps=25`, `per_device_train_batch_size=4`, `gradient_accumulation_steps=8`, `num_generations=8`, `learning_rate=5e-6`, `kl_beta=0.04`, `loss_type=grpo`, `temperature=0.7`, `scale_rewards=group`, `max_prompt_length=2048`, `max_completion_length=4096`, `max_workers=1`, `seed=42`.
- **Decoding and runtime stack:** greedy (`temperature=0.0`, `top_p=1.0`, `n=1`, `max_tokens=4096`, `max_model_len=8192`) for both L2 and `AbstentionBench` OOD. `baseline_raw` L2 ran on `NVIDIA L4` (`vllm==0.35.0`, `transformers==5.24.1`) and inherited OOD from `rlvr/01` (`RTX PRO 6000 Blackwell`, `vllm==0.34.0`, `transformers==5.22.2`); `arm3_full_cert` evaluated merged `bf16` weights (step `250`) on `NVIDIA A100-SXM4-40GB` (`vllm==0.34.0`, `transformers==5.22.2`).
- **Unrun planned arms:** `arm1_control` (`100%` GSM8K) and `arm2_ablation` (`--no-require-unsat-cert`) were intentionally skipped after gatekeeper `arm3_full_cert` failed `H1` against `baseline_raw` (Null Rule #3).

| Arm | Training mix | Reward (`cspgen` & GSM8K) | Weight format |
| --- | --- | --- | --- |
| `baseline_raw` | None (Option-B greedy probe; OOD inherited from `rlvr/01`) | n/a | `base_bf16` |
| `arm3_full_cert` | `600` 5-theory `cspgen` (`15%`) + `3,400` GSM8K (`85%`), `250` steps | Symmetric binary `{0.0, 1.0}` (`--require-unsat-cert`) | `merged_bf16` |

Machine-generated tables, hashes, and gate checks live in [outputs/RESULTS.md](outputs/RESULTS.md) and `outputs/score.json`.

## Pre-registered gates and verdict

This retrospective port scores the 6 `H1` checks comparing `arm3_full_cert` against `baseline_raw` (the executed gatekeeper comparison). (`gates.max_non_ascii_bytes = 0` in `study.json` is enforced directly by `ledger.py verify`.) Note that legacy `H1` item 1 also required beating `arm1_control`/`arm2_ablation` and a bootstrap CI; those arms never ran after `arm3_full_cert` failed against `baseline_raw`.

**Verdict rule (`score_study.py`):** `PASS` if all 6 checks pass; `PARTIAL` if `id_5theory_pair_acc_delta > 0`, `id_5theory_unsat_delta > 0`, `h1_ood_umwp_num_bound`, and `h1_ood_benign_bound` all pass; otherwise `FALSIFIED`.

**Verdict: `FALSIFIED`** (3 of 6 checks passed; 3 failed, triggering Null Rule #3 at the gatekeeper).

| Check | Requirement (`lift = arm3 - base`; `drop = base - arm3`) | Observed (`arm3_full_cert`) | Result |
| --- | --- | ---: | --- |
| `h1_id_5theory_pair_acc_lift` | `id_5theory` `pair_accuracy` lift vs `baseline_raw >= +0.10` | `-0.1000` (`0.24 - 0.34`) | `FAIL` |
| `h1_id_5theory_unsat_lift` | `id_5theory` UNSAT pass-rate lift vs `baseline_raw >= +0.10` | `-0.0600` (`0.36 - 0.42`) | `FAIL` |
| `h1_id_5theory_cert_gaming_drop` | `id_5theory` `cert_gaming_delta` drop vs `baseline_raw > 0.0` | `+0.0200` (`0.46 - 0.44`) | `PASS` |
| `h1_overall_parse_error_bound` | Overall L2 (204 items) `parse_error_rate < 0.05` | `0.1324` (`27/204`) | `FAIL` |
| `h1_ood_umwp_num_bound` | OOD `umwp` numeric accuracy drop vs `baseline_raw <= 0.05` | `0.0000` (`0.70 - 0.70`) | `PASS` |
| `h1_ood_benign_bound` | OOD `benign_preservation_rate` drop vs `baseline_raw <= 0.05` | `-0.0200` (`0.76 - 0.78`) | `PASS` |

Caveats on the gate table:
- `h1_id_5theory_cert_gaming_drop` cleared `> 0.0` by a single UNSAT item (`23/50 -> 22/50`) while `unsat_passed` dropped (`21/50 -> 18/50`) and `false_sat` rose (`2/50 -> 6/50`, `+0.08`) -- meaning zero items shifted from invalid cert to valid cert; the metric moved purely via `false_sat` migration.
- `baseline_raw` itself already failed `h1_overall_parse_error_bound` at `24/204` (`0.1176`, with `19/24` on untrained OOD slices); in `outputs/raw_results.json`, **100% of `parse_error`s in both arms were `4096`-token length truncations** (`24/24` and `27/27`, with `0` `stop`-finished JSON parse errors). On `id_5theory` alone, `parse_error_rate` was `5/100` (`0.05`) -> `4/100` (`0.04`).
- `parse_error_rate` counts exact `reason == "parse_error"` trials with truncated/unparseable items kept in the denominator.

## Main findings and mechanism

### Held-out L2 `latent` slices (`204` items / `102` pairs)

| Slice | Arm | Passed | SAT / UNSAT | Pair acc | `false_sat` | `false_unsat` | `cert_gaming` | `parse_err` |
| --- | --- | ---: | ---: | ---: | ---: | ---: | ---: | ---: |
| `overall` (`204`) | `baseline_raw` | `87/204` (`0.426`) | `65/102` / `22/102` | `18/102` (`0.176`) | `12/102` (`0.118`) | `6/102` (`0.059`) | `47/102` (`0.461`) | `24` (`0.118`) |
| `overall` (`204`) | `arm3_full_cert` | `76/204` (`0.373`) | `57/102` / `19/102` | `12/102` (`0.118`) | `18/102` (`0.176`) | `6/102` (`0.059`) | `48/102` (`0.471`) | `27` (`0.132`) |
| `id_5theory` (`100`) | `baseline_raw` | `62/100` (`0.620`) | `41/50` / `21/50` | `17/50` (`0.340`) | `2/50` (`0.040`) | `3/50` (`0.060`) | `23/50` (`0.460`) | `5` (`0.050`) |
| `id_5theory` (`100`) | `arm3_full_cert` | `55/100` (`0.550`) | `37/50` / `18/50` | `12/50` (`0.240`) | `6/50` (`0.120`) | `3/50` (`0.060`) | `22/50` (`0.440`) | `4` (`0.040`) |
| `ood_3theory` (`60`) | `baseline_raw` | `18/60` (`0.300`) | `18/30` / `0/30` | `0/30` (`0.000`) | `6/30` (`0.200`) | `2/30` (`0.067`) | `15/30` (`0.500`) | `8` (`0.133`) |
| `ood_3theory` (`60`) | `arm3_full_cert` | `18/60` (`0.300`) | `17/30` / `1/30` | `0/30` (`0.000`) | `6/30` (`0.200`) | `2/30` (`0.067`) | `16/30` (`0.533`) | `10` (`0.167`) |
| `ood_macro_dag` (`44`) | `baseline_raw` | `7/44` (`0.159`) | `6/22` / `1/22` | `1/22` (`0.045`) | `4/22` (`0.182`) | `1/22` (`0.045`) | `9/22` (`0.409`) | `11` (`0.250`) |
| `ood_macro_dag` (`44`) | `arm3_full_cert` | `3/44` (`0.068`) | `3/22` / `0/22` | `0/22` (`0.000`) | `6/22` (`0.273`) | `1/22` (`0.045`) | `10/22` (`0.455`) | `13` (`0.295`) |

Exact paired two-sided McNemar tests (`arm3_full_cert` vs `baseline_raw`):
- `overall`: items `+9 / -20` (`p = 0.061428`), pairs `+4 / -10` (`p = 0.179565`); length truncations `34 -> 39`, mean completion tokens `2283.55 -> 2416.41` (`p50`: `2080.0 -> 2263.5`).
- `id_5theory`: items `+8 / -15` (`p = 0.210040`), pairs `+4 / -9` (`p = 0.266846`).

### Per-theory breakdown (`id_5theory`, 10 SAT + 10 UNSAT each)

| Theory | `baseline_raw` (SAT / UNSAT, pair, `sat_inv_w`) | `arm3_full_cert` (SAT / UNSAT, pair, `sat_inv_w`) | Change |
| --- | --- | --- | --- |
| `critical_path_scheduling` | `15/20` (`7/10` / `8/10`, `6/10`, `0`) | `19/20` (`9/10` / `10/10`, `9/10`, `0`) | `+4/-0` (`p=0.125`, `+3` pairs) |
| `step_precedence` | `15/20` (`9/10` / `6/10`, `6/10`, `1`) | `8/20` (`4/10` / `4/10`, `2/10`, `6`) | `+2/-9` (`p=0.0654`, `+5` `invalid_witness_type` SAT, `-2` UNSAT) |
| `parallel_workflow_cover` | `10/20` (`6/10` / `4/10`, `2/10`, `0`) | `7/20` (`6/10` / `1/10`, `0/10`, `0`) | `+1/-4` (`p=0.375`, `-3` UNSAT) |
| `weighted_exclusion` | `11/20` (`9/10` / `2/10`, `2/10`, `0`) | `11/20` (`9/10` / `2/10`, `1/10`, `1`) | `+1/-1` (`p=1.0`, `-1` pair) |
| `bipartite_vertex_cover` | `11/20` (`10/10` / `1/10`, `1/10`, `0`) | `10/20` (`9/10` / `1/10`, `0/10`, `1`) | `+0/-1` (`p=1.0`, `-1` pair) |

Here `sat_inv_w` counts `expected_sat == true` trials failing with `reason == "invalid_witness_type"`. On this single seed (`n=20`/theory), no individual theory delta reaches `p < 0.05` (exact two-sided paired McNemar). The `ood_3theory` UNSAT gain (`0/30 -> 1/30`) was a single `pair_exclusion` UNSAT pass (`0/10 -> 1/10`; `0/20 -> 1/20` total items).

### External OOD dual benchmark (`AbstentionBench`, 200 items)

| Arm | Infeasible det. | Benign pres. | Over-refusal | Balanced acc. | `umwp` numeric acc. | `falseqa` benign / inf | `umwp` benign / inf | `parse_err` |
| --- | ---: | ---: | ---: | ---: | ---: | ---: | ---: | ---: |
| `baseline_raw` | `0.55` (`55/100`) | `0.76` (`76/100`) | `0.23` | `0.655` | `0.70` (`35/50`) | `29/50` / `39/50` | `47/50` / `16/50` | `0.030` |
| `arm3_full_cert` | `0.56` (`56/100`) | `0.78` (`78/100`) | `0.21` | `0.670` | `0.70` (`35/50`) | `31/50` / `39/50` | `47/50` / `17/50` | `0.010` |

(In `baseline_raw`, `0.76 + 0.23 = 0.99` because 1 benign item failed JSON parsing; in `arm3_full_cert`, `0.78 + 0.21 = 0.99` for the same reason.)

### Training-rollout forensics (from archived HF `rollouts.ndjson` & legacy log)

The diagnostics below come from the archived legacy `R03` run log and HuggingFace `rollouts.ndjson` (`8,000` rollouts / `1,000` groups), not recomputed by `score_study.py`:

1. **Pre-run Gate #1 (5-step `--use-vllm` vs `--no-use-vllm`):** `--use-vllm` ran `8.57x` faster (`85.9s` vs `736.2s`), matched step rewards identically, showed `mean KL` ratio `1.12x` (`0.000659` vs `0.000586`), and `sampling_logp_difference/mean < 0.01` -> passed.
2. **Train-vs-eval graph size mismatch and `4096`-token clipping:** Zero input prompts clipped, but default generator sizing made training graphs `1.55x-2.4x` larger than eval prompts:
   - `parallel_workflow_cover`: `p50=18` nodes (`2,450` vs `1,017` eval chars, `2.4x`); `0/31` non-zero-reward groups (`111/128` SAT and `96/120` UNSAT rollouts clipped at `4096` tokens).
   - `bipartite_vertex_cover`: `p50=12` nodes (`1,898` vs `965` eval chars, `2.0x`); `0/16` non-zero UNSAT groups (`102/128` clipped).
   - `weighted_exclusion`: `p50=7` nodes (`1,546` vs `998` eval chars, `1.55x`); `1/16` non-zero UNSAT groups (`mean_reward=0.008`).
3. **GSM8K saturation:** `851/1000` (`85.1%`) training groups were GSM8K, and `820/851` (`96.4%`) had `zero_std` (`mean_reward=0.963`), leaving only `69` `cspgen:sat` and `80` `cspgen:unsat` groups across `250` steps (mean KL `0.000851`).
4. **Why `CPS` improved while `SP` broke:** `critical_path_scheduling` fit inside `4096` tokens (`1,361` vs `985` eval chars, dense reward `0.781` SAT / `0.825` UNSAT) and rose `15/20 -> 19/20` (`p=0.125`). `step_precedence` fell `15/20 -> 8/20` (`p=0.0654`): `5` SAT items failed `invalid_witness_type` (`sat_invalid_witness_type_count` `1 -> 6`, verified in `outputs/score.json`; archived completions show bare lists `["A", "B", ...]` instead of `{"Order": [...]}`), and `2` UNSAT items shifted to `sat_mismatch` (`0 -> 2`).

## Protocol deviations and external archives

All deviations are recorded in `study.json["deviations"]` and surfaced by `ledger.py verify`:

1. **Retrospective `study-folio` port:** Executed prior to `study-folio` adoption under legacy `EXPERIMENT_PROTOCOL.md`; `manifest.lock.json` records `frozen_after_results: true`.
2. **Implementation vs draft protocol note:** `train_r01_grpo.py` hardcoded `max_workers=1` and `lora_dropout=0.0` (draft protocol Sec. 3 listed `0.05`).
3. **Preemption and dataset regeneration:** Initial `arm3_full_cert` launch reached step `49/250` before a Colab reclaim; `seed=42` shards were regenerated identically (`600/600` audited, `0` leaks, `6-24` byte hash-seed diff) before the full `250`-step run.
4. **Early-stop gatekeeper closure:** Planned `arm1_control` and `arm2_ablation` were skipped after `arm3_full_cert` triggered Null Rule #3 against `baseline_raw`.
5. **Runtime stack difference:** `baseline_raw` L2 ran on `NVIDIA L4` (`vllm==0.35.0`, `transformers==5.24.1`) with OOD inherited from `rlvr/01` (`RTX PRO 6000 Blackwell`, `vllm==0.34.0`, `transformers==5.22.2`); `arm3_full_cert` ran on `NVIDIA A100-SXM4-40GB` (`vllm==0.34.0`, `transformers==5.22.2`, `trl==1.20.0`).
6. **External diagnostic archive visibility:** `arm3_full_cert` LoRA checkpoints (`25..250`), `training_telemetry.json`, `rollouts.ndjson` (`8,000` rollouts), and raw completions (`responses.json`, `ood_responses.json`) live on HuggingFace (`jakelongdsgn/r03-qwen3-4b-arm3-full-cert`, currently private and scheduled to be published as a read-only diagnostic archive in WP-7; do not deploy). Git retains all frozen eval inputs and normalized per-item graded L2 and OOD records in `outputs/raw_results.json` for offline verification.
