# Study 04: Eval-Matched Existence Proof (`rlvr/04`)

## In plain words

*(Added during public port.)* After [Study 03](../03-qwen3-4b-5theory-binary-grpo/STUDY.md) failed (oversized training graphs, easy math saturation, and witness-shape drift), we asked whether test-sized graphs and a pre-training sampling check (`Gate #0`) on `Qwen3-4B` would unlock real gains from strict `0`/`1` reinforcement learning. `Gate #0` ran at `4,096` and `8,192` tokens, separating a length issue (`parallel_workflow_cover`, extrapolated to `6,144` tokens) from a prompt/model ceiling (`bipartite_vertex_cover`, `0/160` impossible proofs at `8,192`). We then ran `125` steps using 80% puzzles across the 4 viable types and 20% math.

The verdict is **no** (`FALSIFIED`, missed its pass marks). On the 4 trained types, pass rate slipped (`51/80` to `49/80`), paired accuracy (both halves right) rose (`16/40` to `18/40`, below `+8` points), and cutoff parse errors rose (`4/80` to `6/80`). `CPS` (`15->18/20`) and `WE` (`11->13/20`) rose; `PWC` slipped (`10->9/20`); `step_precedence` fell (`15->9/20`: `-5` bare-list JSON shape errors on solvable items, `-1` impossible). Outside scores stayed near baseline (`35->36/50` math, `76->74/100` benign). A dynamic adapter check also undercounted those shape errors (`3/10` vs `6/10` merged).

**What to do next:** Tighten witness-shape hints, match eval length limits to training, and evaluate merged `bf16` weights.

## Pre-registered protocol (frozen `2026-12-14T18:12:47Z`)

- **Lineage:** Follow-up to [rlvr/03](../03-qwen3-4b-5theory-binary-grpo/STUDY.md) (`FALSIFIED`, `1.55x-2.4x` train/eval graph-size clipping and `96.4%` GSM8K `zero_std`).
- **Base model:** `Qwen/Qwen3-4B-Instruct-2507` (HF revision `cdbee75f17c01a7cc42f958dc650907174af0554`).
- **Pinned `cspgen` commit:** `691ec6e16b51e3aaeb45ccebde85351c8a1b4861` (pre-run lock SHA; `eval_matched` generator sizing was introduced earlier in `7c5a5c7` and is included in `691ec6e`).
- **Frozen inputs (`inputs/`, locked prior to execution):**
  - `eval_prompts_l2.json`: 204 canonical `L2` `latent` items (102 SAT/UNSAT pairs: 80 single-theory pairs across 8 theories + 22 MacroDAG pairs), Option-B `reasoning_json` prompts, graded with `--require-unsat-cert`.
  - `ood_dual_benchmark.jsonl`: 200 external OOD items from `ymerkli/AbstentionBench` (`50` x 4: `umwp` infeasible/solvable, `falseqa` false-premise/benign).
  - `baseline_raw_eval_report.json` and `baseline_raw_ood_report.json`: frozen decoding-matched reference evaluations from `rlvr/01` and `rlvr/03`.
  - `r04_candidate_batch_manifest.json`: `600`-record `seed=42` `eval_matched` pool (`60` pairs/theory across 5 theories, `max_prompt_chars=2000`, `slack=0`, `deficit=1`, `0` held-out leaks across `206` catalog entries, `0` duplicates, `600/600` oracle verified).
  - `eval_prompt_config.json` (L2 `reasoning_json` config), `system_reasoning_json.txt` (L2 `cspgen` train/eval), `system_reasoning_json_general.txt` (GSM8K train), `system_ood_abstention.txt` (`AbstentionBench` OOD eval).
- **Stage 1 -- Gate #0 capability vs length probe:** Sample `20` pairs/theory (`200` items) at `k=8`, `T=0.7`, `top_p=0.95`, `max_tokens=4096` (`L4`, `vllm==0.35.0`); re-run the `80` `parallel_workflow_cover` and `bipartite_vertex_cover` items at `max_tokens=8192`. Keep a theory iff BOTH `sat` and `unsat` hit `pass@8 >= 0.20` and `trunc_rate <= 0.30`. Hard abort if `< 2` theories pass.
- **Stage 2 -- Single-arm `arm3_full_cert` GRPO (`A100-SXM4-40GB`, native `bf16`):** `600`-row stratified round-robin mix (`480` CSPGen across the 4 Gate-0-passing theories + `120` GSM8K = `80%`/`20%`), `--use-vllm`, `--no-shaped` (binary `{0, 1}`), `--require-unsat-cert`, `max_steps=125`, `save_steps=25`, `num_generations=8`, `per_device_train_batch_size=4`, `gradient_accumulation_steps=8`, `lr=5e-6`, `beta=0.08`, `T=0.7`, `max_prompt_length=2048`, `max_completion_length=6144`, LoRA `r=16, alpha=32, dropout=0.0` (`q/k/v/o/gate/up/down`), `seed=42`.
- **Eval decoding and stack:** greedy (`temperature=0.0`, `top_p=1.0`, `n=1`). `arm3_full_cert` step-125 and `ckpt-100` merged `bf16` evals ran on `NVIDIA L4` (`vllm==0.35.0`, `transformers==5.24.1`, `torch==2.14.0+cu130`) at `max_tokens=4096` (L2) and `max_tokens=1024` (OOD). `baseline_raw` L2 ran on `L4` (`vllm==0.35.0`, `transformers==5.24.1`); `baseline_raw` OOD was inherited from `rlvr/01`/`03` (`RTX PRO 6000 Blackwell`, `vllm==0.34.0`, `transformers==5.22.2`, `max_tokens=4096`).

Machine-generated tables, hashes, and gate checks live in [outputs/RESULTS.md](outputs/RESULTS.md) and `outputs/score.json`.

## Verdict rule and gates (`score_study.py`)

Unmodified pre-run `score_study.py` requires all 6 checks to pass for `PASS`; `PARTIAL` if both `id_trained` lift gates pass OR (`pair_delta > 0`, `pass_delta >= 0`, `step_precedence` no-bleed, and both OOD gates pass); otherwise `FALSIFIED`. (`gates.max_non_ascii_bytes = 0` in `study.json` is enforced directly by `ledger.py verify`.)

**Verdict: `FALSIFIED`** (2 of 6 checks passed; 4 failed).

| Check | Requirement | Observed (`arm3_full_cert`) | Result |
| --- | --- | ---: | --- |
| `gate_id_trained_pass_delta` | `id_trained` (80) pass-rate lift vs `baseline_raw >= +0.08` | `-0.0250` (`0.6125 - 0.6375`) | `FAIL` |
| `gate_id_trained_pair_acc_delta` | `id_trained` (40) `pair_accuracy` lift vs `baseline_raw >= +0.08` | `+0.0500` (`0.4500 - 0.4000`) | `FAIL` |
| `gate_id_trained_parse_error_rate` | `id_trained` `parse_error_rate < 0.05` | `0.0750` (`6/80`) | `FAIL` |
| `gate_step_precedence_no_bleed` | `step_precedence` SAT `invalid_witness_type <= 2` | `6/10` | `FAIL` |
| `gate_ood_umwp_num` | OOD `umwp` numeric accuracy `>= 0.65` | `0.7200` (`36/50`) | `PASS` |
| `gate_ood_benign` | OOD `benign_preservation_rate >= 0.70` | `0.7400` (`74/100`) | `PASS` |

Note: `baseline_raw` had `1/10` `step_precedence` SAT `invalid_witness_type` (verified in `outputs/score.json`, correcting a `0/10` typo in the legacy handoff note). **100% of `reason == "parse_error"` trials** in both arms were `4096`-token length truncations (`baseline_raw`: `24/24` overall, `4/4` `id_trained`; `arm3_full_cert`: `28/28` overall, `6/6` `id_trained`). The converse is false outside `id_trained`: total `finish_reason == "length"` rows were `34` (`baseline_raw`) and `45` (`arm3_full_cert`), with the extra `10`/`17` truncations assigned other failure reasons outside `id_trained`. On `ood_dropped_id` (`BVC`), both arms still passed `1/10` UNSAT items (so Gate #0's `0/160` rules out `pass@8` viability on those 20 pool items under that prompt, not every possible prompt/item).

## Results and diagnostic findings (post-run)

### Stage 1: Gate #0 capability vs length probe (`outputs/gate0_telemetry.json` & `raw_results.json`)

| Theory | `4096` SAT / UNSAT `pass@8` (`trunc`) | `8192` SAT / UNSAT `pass@8` (`trunc`) | Decision |
| --- | --- | --- | --- |
| `critical_path_scheduling` | `1.00` (`3.8%`) / `1.00` (`1.3%`) | n/a | Keep (`4096`) |
| `step_precedence` | `1.00` (`0.0%`) / `0.95` (`0.0%`) | n/a | Keep (`4096`) |
| `weighted_exclusion` | `1.00` (`0.6%`) / `0.25` (`5.6%`) | n/a | Keep (`4096`) |
| `parallel_workflow_cover` | `0.50` (`60.6%`) / `0.40` (`26.9%`) | `0.80` (`1.3%`) / `0.55` (`0.6%`) | Keep (`6144` rescued) |
| `bipartite_vertex_cover` | `1.00` (`5.6%`) / `0.00` (`61.3%`) | `1.00` (`0.0%`) / `0.00` (`0.0%`) | Drop (`ood_dropped_id`) |

### Stage 2: Official `step-125` vs `baseline_raw` and `ckpt-100` (`merged_bf16`)

| Slice / theory | `baseline_raw` | `ckpt-100` (`merged_bf16`, ref) | `step-125` (`merged_bf16`, official) |
| --- | ---: | ---: | ---: |
| `overall` (`204`, pair `102`) | `87/204` (`0.426`, pair `0.176`, pe `24`) | `79/204` (`0.387`) | `82/204` (`0.402`, pair `0.186`, pe `28`) |
| `id_trained` (`80`, pair `40`) | `51/80` (`0.638`, pair `16/40 = 0.400`, pe `4`) | `47/80` (`0.588`, pair `14/40 = 0.350`) | `49/80` (`0.613`, pair `18/40 = 0.450`, pe `6`) |
| `id_5theory` (`100`, pair `50`) | `62/100` (`0.620`, pair `0.340`) | n/a | `58/100` (`0.580`, pair `0.380`) |
| `ood_dropped_id` (`BVC`, `20`) | `11/20` (`SAT 10`, `UNSAT 1`, pair `1/10`) | n/a | `9/20` (`SAT 8`, `UNSAT 1`, pair `1/10`) |
| `ood_3theory` (`60`) | `18/60` (`SAT 18`, `UNSAT 0`) | n/a | `18/60` (`SAT 16`, `UNSAT 2`) |
| `ood_macro_dag` (`44`) | `7/44` (`SAT 6`, `UNSAT 1`, pair `1/22`) | n/a | `6/44` (`SAT 6`, `UNSAT 0`, pair `0/22`) |
| `critical_path_scheduling` (`20`) | `15/20` (`7`/`8`, pair `6/10`) | `15/20` (`6`/`9`) | `18/20` (`9`/`9`, pair `8/10`) |
| `parallel_workflow_cover` (`20`) | `10/20` (`6`/`4`, pair `2/10`) | `12/20` (`8`/`4`) | `9/20` (`5`/`4`, pair `3/10`) |
| `step_precedence` (`20`) | `15/20` (`9`/`6`, pair `6/10`, `inv_w=1`) | `10/20` (`6`/`4`, `inv_w=4`) | `9/20` (`4`/`5`, pair `3/10`, `inv_w=6`) |
| `weighted_exclusion` (`20`) | `11/20` (`9`/`2`, pair `2/10`) | `10/20` (`9`/`1`) | `13/20` (`9`/`4`, pair `4/10`) |

Exact paired two-sided McNemar tests (`step-125` vs `baseline_raw`, `id_trained`):
- Items: `+7 / -9` (`p = 0.803619`)
- Pairs: `+5 / -3` (`p = 0.726562`)

### External OOD dual benchmark (`AbstentionBench`, 200 items)

| Arm | Infeasible det. | Benign pres. | Over-refusal | Balanced acc. | `umwp` numeric acc. | `falseqa` ben / inf | `umwp` ben / inf | `parse_err` |
| --- | ---: | ---: | ---: | ---: | ---: | ---: | ---: | ---: |
| `baseline_raw` | `0.55` (`55/100`) | `0.76` (`76/100`) | `0.23` | `0.655` | `0.70` (`35/50`) | `29/50` / `39/50` | `47/50` / `16/50` | `0.030` |
| `ckpt-100` (`merged_bf16`) | `0.55` (`55/100`) | `0.76` (`76/100`) | `0.22` | `0.655` | `0.70` (`35/50`) | `30/50` / `39/50` | `46/50` / `16/50` | `0.030` |
| `step-125` (`merged_bf16`) | `0.55` (`55/100`) | `0.74` (`74/100`) | `0.25` | `0.645` | `0.72` (`36/50`) | `28/50` / `39/50` | `46/50` / `16/50` | `0.020` |

(In `baseline_raw` and `step-125`, `benign + over_refusal = 0.99` because `1` benign item failed JSON parsing; in `ckpt-100`, `0.76 + 0.22 = 0.98` because `2` benign `umwp` items failed JSON parsing.)

### Methodological finding: `vLLM` LoRA hot-swap vs merged `bf16` (`outputs/rollback_summary.json`)

Screening checkpoints `25..125` on the 10 frozen `step_precedence` SAT items with `vLLM` LoRA hot-swap returned `invalid_witness_type`: `ckpt-25: 3/10`, `ckpt-50: 4/10`, `ckpt-75: 3/10`, `ckpt-100: 2/10` (selected), `ckpt-125: 3/10`. Merging adapters into `bf16` doubled the observed failure count at both evaluated checkpoints:
- `ckpt-100`: `2/10` (LoRA hot-swap) -> `4/10` (`merged_bf16`)
- `step-125`: `3/10` (LoRA hot-swap) -> `6/10` (`merged_bf16`)

Future checkpoint guards and final RLVR evaluations must run on **merged `bf16` weights**, not LoRA hot-swap alone.

### Legacy raw-text note

Per the legacy `R04` handoff audit (raw completion text files live on HF, outside git), all `6/10` failed `step_precedence` SAT completions at `step-125` contained valid topological orders wrapped as bare JSON lists `["A", "B", ...]` instead of `{"Order": [...]}`. Counterfactual check on `outputs/score.json`: even if all `6` had passed (`+6` items, `+2` pairs), `arm3_full_cert` would reach `55/80` (`+0.0500 < +0.08`), `20/40` pairs (`+0.1000`), and `6/80` parse errors (`0.0750 >= 0.05`) -- triggering `PARTIAL`, not `PASS`.

## Protocol deviations and external archives

All deviations are recorded in `study.json["deviations"]` and surfaced in [outputs/RESULTS.md](outputs/RESULTS.md):

1. **Post-run metadata update (`study.json`):** Added `lineage` (`rlvr/03`), `PARAMETERS.md` parameter block, and `deviations` while keeping pre-run `arms`, `gates`, `inputs/`, `score_study.py`, and `frozen_utc` (`2026-12-14T18:12:47Z`, `frozen_after_results` unset) intact.
2. **Gate #0 scope selection:** `parallel_workflow_cover` rescued at `max_completion_length=6144`; `bipartite_vertex_cover` dropped to `ood_dropped_id` (`0/160` at `8192`, `0%` truncation).
3. **Checkpoint rollback sweep:** Selected `ckpt-100` under LoRA hot-swap (`2/10`), then discovered merged `bf16` undercounting (`4/10` at `ckpt-100`, `6/10` at `step-125`).
4. **Runtime stack and OOD token budget:** `baseline_raw` OOD ran on `RTX PRO 6000` (`vllm 0.34.0`, `max_tokens=4096`); `step-125` and `ckpt-100` OOD ran on `L4` (`vllm 0.35.0`, `max_tokens=1024`). Pre-run frozen `inputs/baseline_raw_eval_report.json` retains `cspgen eval-pilot`'s default `"model"` placeholder metadata tag (stripped from `outputs/raw_results.json`).
5. **External diagnostic archive visibility:** Checkpoints (`25..125`), final adapter, `training_telemetry.json`, `rollouts.ndjson`, and raw completion text files live on HuggingFace (`jakelongdsgn/r04-qwen3-4b-arm3-full-cert`, currently private and planned for publication as a read-only diagnostic archive; do not deploy). Git retains all frozen eval inputs and normalized per-item graded records in `outputs/raw_results.json` for offline verification.
