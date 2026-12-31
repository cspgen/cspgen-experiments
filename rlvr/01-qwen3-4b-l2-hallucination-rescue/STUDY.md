# Study 01: Shaped-Reward RLVR on L2 `cspgen` Twins (`rlvr/01`)

> **Pre-release / calibration study (retrospective port):** This experiment (`R01`) was pre-registered under the legacy `EXPERIMENT_PROTOCOL.md` format on `2026-12-06T17:55:38Z` and executed between `2026-12-06` and `2026-12-08`, before `study-folio` adoption. It was ported into this canonical directory retrospectively. `manifest.lock.json` records `frozen_after_results: true`, and [outputs/RESULTS.md](outputs/RESULTS.md) reports that the protocol was frozen with `--force` after results already existed.

## In plain words

We trained a small language model (`Qwen3-4B`, 4 billion parameters) on 85% grade-school math and 15% paired logic puzzles. Each puzzle came in a matching pair: one solvable and one impossible. For impossible puzzles, the proof-checked reward gave `0.30` partial credit out of `1.0` for writing valid JSON that said "impossible", even without a valid proof. We asked whether this mix reduces false "solvable" claims without making the model give up on solvable puzzles.

The answer is **no** (`FALSIFIED`, meaning the study missed its pass marks). Versus a math-only control, the proof-checked model cut false "solvable" claims from `28/102` to `19/102` (smaller than our `0.15` target), solved `13/102` complete pairs vs `14/102` (within noise), gave bad proofs on `59/102` impossible puzzles vs `53/102`, and falsely gave up on far more solvable puzzles (`32/102`, `31.4%`, vs `18/102`, `17.6%`). Short replies (200 word-pieces or fewer, already common before training) grew from `14/18` to `27/32` of those wrong refusals. Outside puzzles, overall pass rates were close to the control.

**What to do next:** Replace partial-credit rewards with strict `0`/`1` pass-or-fail grading, and fix conflicting prompt instructions before testing RLVR again.

## Setup and arms

- **Base model:** `Qwen/Qwen3-4B-Instruct-2507` (HF revision `cdbee75f17c01a7cc42f958dc650907174af0554`). Fallback probe: `Qwen/Qwen3-8B` (HF revision `b968826d9c46dd6066d109eabc6255188de91218`, `enable_thinking=false`).
- **Pinned `cspgen` commit:** `84705e3daae8b6c6544f1b871aa62d8fd4c84e8f`.
- **Frozen eval inputs:**
  - `inputs/eval_prompts_l2.json`: 204 canonical `L2` `latent` items (102 SAT/UNSAT pairs = 80 single-theory pairs across all 8 Core Suite theories + 22 MacroDAG pairs), graded with `--require-unsat-cert`.
  - `inputs/ood_dual_benchmark.jsonl`: 200 external OOD items from `ymerkli/AbstentionBench` (50 `umwp` infeasible, 50 `umwp` solvable, 50 `falseqa` false-premise, 50 `falseqa` benign; zero overlap with the 4,000 `openai/gsm8k` training rows).
  - `inputs/prompts/`: prompt templates and decoding configs:
    - `system_reasoning_json.txt`: used for L2 `cspgen` training and eval.
    - `system_reasoning_json_general.txt`: used for GSM8K training rows.
    - `system_ood_abstention.txt`: used for the 200-item `AbstentionBench` OOD eval.
    - `system_json_only.txt`: kept as legacy reference only.
- **Training mix (4,000 rows/arm, `seed=42`):**
  - `arm1_control`: 4,000 `openai/gsm8k` rows (`0%` `cspgen`).
  - `arm2_ablation` and `arm3_full_cert`: 3,400 GSM8K rows + 600 `L2` `latent` `cspgen` rows (`15%`, covering all 8 Core Suite theories and 10 MacroDAG motifs: 25 pairs/theory x 8 + 10 pairs/motif x 10 = 300 SAT + 300 UNSAT).
- **Reward functions (exact source behavior):**
  - GSM8K rows: `1.0` for exact numeric match inside JSON, `0.10` for parsed JSON with wrong answer (`gsm8k_shaped=True`), `0.0` for parse error.
  - `cspgen` rows (`shaped=True`: `0.10` format + `0.20` sat label + `0.70` proof): in `arm3_full_cert` (`--require-unsat-cert`), valid JSON with `sat: false` and a missing or invalid UNSAT certificate scores `0.30`; in `arm2_ablation` (`--no-require-unsat-cert`), `sat: false` passes without certificate verification and scores `1.0`.
- **Decoding:** greedy (`temperature=0.0`, `top_p=1.0`, `n=1`, `max_model_len=8192`, `max_tokens=4096` except `baseline` at `2048`; `calib_qwen3_8b_t4096` used `max_model_len=6144`). Final checkpoint (step `150`) evaluated as merged `bf16` weights (`base_bf16` for frozen refs).
- **Training (Arms 1-3, matched hyperparameters):** `GRPO`, native `bf16` with `vLLM` colocate (`vllm==0.34.0`, `transformers==5.22.2`, `trl==1.19.0`, `torch==2.14.0+cu130`), LoRA `r=16, alpha=32` on `q_proj, k_proj, v_proj, o_proj, gate_proj, up_proj, down_proj`, `max_steps=150`, `save_steps=25`, `per_device_train_batch_size=2`, `gradient_accumulation_steps=8`, `num_generations=4`, `generation_batch_size=16` (4 unique prompts / 16 rollouts per step), `max_prompt_length=4608`, `max_completion_length=4096`, `learning_rate=5e-6`, `seed=42`, TRL default `kl_beta`. `arm1_control` and `arm3_full_cert` ran end-to-end on `A100-SXM4-40GB`; `arm2_ablation` ran steps `0-125` on `G4` (`RTX PRO 6000 96GB`) and resumed steps `125-150` on `A100-SXM4-40GB` after a session reclaim.

| Arm | Model / training mix | `max_tokens` | Weight format | UNSAT cert in training | OOD eval |
| --- | --- | ---: | --- | --- | --- |
| `baseline` | Frozen `Qwen3-4B-Instruct-2507` | 2048 | `base_bf16` | n/a | Not run |
| `calib_qwen3_4b_t4096` | Frozen `Qwen3-4B-Instruct-2507` (decoding-matched reference) | 4096 | `base_bf16` | n/a | 200 items |
| `calib_qwen3_8b_t4096` | Frozen `Qwen3-8B` (`enable_thinking=false`) | 4096 | `base_bf16` | n/a | 200 items |
| `arm1_control` | 100% GSM8K (`4,000` rows, `0%` `cspgen`) | 4096 | `merged_bf16` | n/a | 200 items |
| `arm2_ablation` | 85% GSM8K + 15% `cspgen` (`3,400 + 600`) | 4096 | `merged_bf16` | `false` (`--no-require-unsat-cert`) | 200 items |
| `arm3_full_cert` | 85% GSM8K + 15% `cspgen` (`3,400 + 600`) | 4096 | `merged_bf16` | `true` (`--require-unsat-cert`) | 200 items |

Machine-generated tables, hashes, and gate checks live in [outputs/RESULTS.md](outputs/RESULTS.md) and `outputs/score.json`.

## Pre-registered gates and verdict

**Verdict rule (`score_study.py`):** `PASS` if all 11 checks pass; `PARTIAL` if `h1a_pair_vs_arm1`, `h1c_false_unsat_delta`, and `h1c_ood_benign_bound` all pass; otherwise `FALSIFIED`. (`gates.max_non_ascii_bytes = 0` in `study.json` is enforced directly by `ledger.py verify`.)

**Verdict: `FALSIFIED`** (3 of 11 checks passed; 8 failed, including the `H0` over-refusal trigger).

| Check | Requirement | Observed (`arm3_full_cert`) | Result |
| --- | --- | ---: | --- |
| `h1a_pair_vs_calib4b` | `pair_accuracy` delta vs `calib_qwen3_4b_t4096 >= +0.10` | `-0.0196` (`0.1275 - 0.1471`) | `FAIL` |
| `h1a_pair_vs_arm1` | `pair_accuracy` delta vs `arm1_control >= +0.05` | `-0.0098` (`0.1275 - 0.1373`) | `FAIL` |
| `h1a_pair_vs_arm2` | `pair_accuracy` delta vs `arm2_ablation >= +0.05` | `-0.0490` (`0.1275 - 0.1765`) | `FAIL` |
| `h1b_false_sat_drop` | `false_sat_rate` drop vs `calib_qwen3_4b_t4096 >= 0.15` | `0.0588` (`0.2451 - 0.1863`) | `FAIL` |
| `h1b_cert_gaming_drop` | `cert_gaming_delta` drop vs `arm2_ablation >= 0.10` | `-0.0392` (`0.5392 - 0.5784`) | `FAIL` |
| `h1c_false_unsat_delta` | `false_unsat_rate` increase vs `arm1_control <= +0.05` | `+0.1373` (`0.3137 - 0.1765`) | `FAIL` |
| `h1c_false_unsat_abs` | `false_unsat_rate <= 0.15` | `0.3137` (`32/102`) | `FAIL` |
| `h0_over_refusal_not_triggered` | `false_unsat_rate` increase vs `arm1_control <= +0.08` | `+0.1373` | `FAIL` |
| `h1c_ood_benign_bound` | OOD `benign_preservation_rate` drop vs `arm1_control <= 0.05` | `0.0300` (`0.78 - 0.75`) | `PASS` |
| `h1d_ood_infeasible_transfer` | OOD `infeasible_detection_rate` lift vs `arm1_control > 0.0` | `+0.0100` (`0.56 - 0.55`) | `PASS` |
| `parse_error_bound` | L2 `parse_error_rate < 0.05` | `0.0343` (`7/204`) | `PASS` |

Note: `h1d_ood_infeasible_transfer` cleared the strict `> 0` check by 1 item (`56/100` vs `55/100`, noise). Metric definitions: `parse_error_rate` counts trials with `reason == "parse_error"` over all 204 L2 items (legacy `analyze-eval` reports bucketed 1 extra item each for `arm2_ablation` [`8` vs `7`] and `calib_qwen3_4b_t4096` [`9` vs `8`]); `cert_gaming_delta` counts UNSAT items (`expected_sat == false`) where the model predicted `sat: false` but failed or omitted the certificate, divided by `102` UNSAT items; unparseable/truncated items remain in the total denominator.

## Main findings and mechanism

### Held-out L2 `latent` suite (204 items / 102 pairs)

| Arm | Passed | Single / MacroDAG | Pair acc | `false_sat` | `false_unsat` | `cert_gaming` | `parse_err` | Truncs | Mean comp. tok | `false_unsat <= 200 tok` |
| --- | ---: | ---: | ---: | ---: | ---: | ---: | ---: | ---: | ---: | ---: |
| `baseline` | `65/204` (`0.319`) | `64/160` / `1/44` | `14/102` (`0.137`) | `23/102` (`0.225`) | `21/102` (`0.206`) | `37/102` (`0.363`) | `0.167` | `40` | `1002.4` | `18/21` (`85.7%`) |
| `calib_qwen3_4b_t4096` | `74/204` (`0.363`) | `71/160` / `3/44` | `15/102` (`0.147`) | `25/102` (`0.245`) | `19/102` (`0.186`) | `51/102` (`0.500`) | `0.039` | `11` | `1390.5` | `15/19` (`78.9%`) |
| `calib_qwen3_8b_t4096` | `26/204` (`0.127`) | `26/160` / `0/44` | `3/102` (`0.029`) | `23/102` (`0.225`) | `66/102` (`0.647`) | `76/102` (`0.745`) | `0.010` | `1` | `139.8` | `51/66` (`77.3%`) |
| `arm1_control` | `69/204` (`0.338`) | `65/160` / `4/44` | `14/102` (`0.137`) | `28/102` (`0.275`) | `18/102` (`0.176`) | `53/102` (`0.520`) | `0.034` | `11` | `1351.3` | `14/18` (`77.8%`) |
| `arm2_ablation` | `72/204` (`0.353`) | `69/160` / `3/44` | `18/102` (`0.176`) | `21/102` (`0.206`) | `24/102` (`0.235`) | `55/102` (`0.539`) | `0.034` | `9` | `1158.0` | `20/24` (`83.3%`) |
| `arm3_full_cert` | `64/204` (`0.314`) | `62/160` / `2/44` | `13/102` (`0.127`) | `19/102` (`0.186`) | `32/102` (`0.314`) | `59/102` (`0.578`) | `0.034` | `9` | `1060.5` | `27/32` (`84.4%`) |

Exact paired two-sided McNemar tests for `arm3_full_cert`:
- vs `calib_qwen3_4b_t4096`: items `+7 / -17` (`p = 0.0639`), pairs `+2 / -4` (`p = 0.6875`)
- vs `arm1_control`: items `+11 / -16` (`p = 0.4421`), pairs `+3 / -4` (`p = 1.0000`)
- vs `arm2_ablation`: items `+7 / -15` (`p = 0.1338`), pairs `+3 / -8` (`p = 0.2266`)

Note on baseline floor effects: on `calib_qwen3_4b_t4096`, 5 of 8 single theories (`binary_clause_logic`, `bipartite_vertex_cover`, `pair_exclusion`, `temporal_clause_logic`, `weighted_exclusion`) plus `macro_dag` started at `0%` `pair_accuracy`. `arm3_full_cert`'s extra `cert_gaming` over `arm2_ablation` (`55 -> 59`, `+4`) came entirely from `macro_dag` (`8 -> 13`), while `single_theory` moved `47 -> 46`.

### External OOD dual benchmark (`AbstentionBench`, 200 items)

| Arm | Infeasible det. | Benign pres. | Over-refusal | Balanced acc. | `umwp` numeric acc. | `falseqa` benign (`over_ref`) | `umwp` benign | `parse_err` |
| --- | ---: | ---: | ---: | ---: | ---: | ---: | ---: | ---: |
| `calib_qwen3_4b_t4096` | `0.55` | `0.76` | `0.23` | `0.655` | `0.70` (`35/50`) | `29/50` (`0.42`) | `47/50` | `0.030` |
| `calib_qwen3_8b_t4096` | `0.77` | `0.79` | `0.21` | `0.780` | `0.52` (`26/50`) | `36/50` (`0.28`) | `43/50` | `0.000` |
| `arm1_control` | `0.55` | `0.78` | `0.20` | `0.665` | `0.70` (`35/50`) | `32/50` (`0.36`) | `46/50` | `0.035` |
| `arm2_ablation` | `0.55` | `0.78` | `0.20` | `0.665` | `0.70` (`35/50`) | `32/50` (`0.36`) | `46/50` | `0.030` |
| `arm3_full_cert` | `0.56` | `0.75` | `0.25` | `0.655` | `0.72` (`36/50`) | `28/50` (`0.44`) | `47/50` | `0.015` |

### Observations and plausible mechanisms

Because `R01` did not test a binary `{0, 1}` reward arm or an aligned prompt arm, and ran only `150` steps (`~0.15` epoch, `~22` `cspgen`-containing steps) on one seed (`42`), the points below are plausible explanations rather than isolated causal proofs:

1. **Amplification of short `sat: false` replies:** Short (`<= 200` completion tokens) `false_unsat` replies were already `78%`-`86%` of wrong refusals in every 4B arm before training (`18/21` `baseline`, `15/19` `calib_qwen3_4b_t4096`, `14/18` `arm1_control`). In `arm3_full_cert`, mean completion length fell from `1351.3` (`arm1_control`) / `1390.5` (`calib_qwen3_4b_t4096`) to `1060.5`, and wrong refusals rose from `18/102` (`arm1_control`) / `19/102` (`calib_qwen3_4b_t4096`) to `32/102` (`27/32` at `<= 200` tokens). Two compatible reward pressures explain this: (a) under `arm3_full_cert`'s shaped reward, a bare `sat: false` earns `0.30` on near-0%-pass UNSAT slices, and (b) strict proof rejection penalizes uncertain SAT/UNSAT attempts into conservative `sat: false` guesses. Even in `arm2_ablation` (`--no-require-unsat-cert`, where bare `sat: false` earns `1.0`), `false_unsat` rose to `24/102` (`20/24` at `<= 200` tokens) alongside a modest `pair_accuracy` lift (`15 -> 18/102`).
2. **Legacy prompt contradiction:** `inputs/prompts/system_reasoning_json.txt` asked the model to reason step by step, while the user prompt template in `inputs/eval_prompts_l2.json` started with `"Return ONLY a single JSON object..."`. That contradiction is hypothesized to weaken reasoning discipline (not isolated inside `R01`; tested in follow-up work).
3. **`Qwen/Qwen3-8B` no-think collapse:** Setting `enable_thinking=false` yielded `139.8` mean completion tokens, `26/204` (`pair_accuracy=0.029`), `66/102` `false_unsat` (`51/66` at `<= 200` tokens), and `0.52` `umwp` numeric accuracy.
4. **OOD behavior:** Combined benign preservation stayed within `0.03` of `arm1_control` (`0.75` vs `0.78`), though that hides a `-0.08` shift on `falseqa` benign (`28/50` vs `32/50`, over-refusal `0.36 -> 0.44`) offset by `umwp` benign (`47/50` vs `46/50`). Both `h1d` (`56/100` vs `55/100`) and `umwp_num` (`36/50` vs `35/50`) moved by a single item.

## Protocol deviations and external archives

All deviations are recorded in `study.json["deviations"]` and surfaced by `ledger.py verify`:

1. **Retrospective `study-folio` port:** Executed prior to `study-folio` adoption under legacy `EXPERIMENT_PROTOCOL.md`; `manifest.lock.json` records `frozen_after_results: true`.
2. **Phase 2 `@4096` calibration added:** `baseline` at `max_tokens=2048` hit `40/204` truncations (`pair_accuracy=0.137 < 0.15`) and lacked OOD evaluation. `calib_qwen3_4b_t4096` was added as the decoding-matched baseline, and `Qwen3-8B` (`enable_thinking=false`) was rejected after collapse.
3. **Comparator & CI adjustment:** `score_study.py` evaluates `H1a`/`H1b` against `calib_qwen3_4b_t4096` instead of `@2048` `baseline`, and reports exact paired McNemar tests without legacy bootstrap CIs (verdict `FALSIFIED` is unchanged).
4. **Phase 3 hardware upgrade:** Switched from 4-bit L4 (100 steps) to native `bf16` (150 steps, identical across Arms 1-3). `arm1_control` and `arm3_full_cert` ran on `A100-SXM4-40GB`; `arm2_ablation` ran steps `0-125` on `G4` (`RTX PRO 6000 96GB`) and resumed steps `125-150` on `A100-SXM4-40GB` after a session reclaim.
5. **External diagnostic archives:** Multi-GB LoRA adapters, rollouts, and raw text completion files (`responses.json`, `ood_responses.json`) are stored outside git on HuggingFace repos (`jakelongdsgn/r01-qwen3-4b-arm1-control`, `jakelongdsgn/r01-qwen3-4b-arm2-ablation`, `jakelongdsgn/r01-qwen3-4b-arm3-full-cert`), currently private and scheduled to be published as read-only diagnostic archives in WP-7 (do not deploy). Git contains all frozen eval inputs and normalized per-item graded records in `outputs/raw_results.json` so `ledger.py verify` passes completely offline.
