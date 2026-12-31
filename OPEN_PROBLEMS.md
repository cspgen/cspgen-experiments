# Open problems

What the studies have shown to go wrong and not solved. As of `2026-12-31`.

A problem belongs here if it was **seen in a study or audit** and **an answer changes what we do next**. Untested ideas are listed separately under [Not tested](#not-tested).

## 1. RLVR transfer on stronger or reasoning-native base models

Five studies on `Qwen/Qwen3-4B-Instruct-2507` failed to show positive RLVR transfer. After schema fixes, the 4B instruct model already saturated `critical_path_scheduling` and `step_precedence` zero-shot, while `weighted_exclusion` impossible proofs regressed under tiny policy movement (`kl` near `0.001`).

- **Cheapest next test:** Run Gate #0 and a single `arm3_full_cert` binary GRPO study (`rlvr/06`) on a stronger or reasoning-native model (for example `Qwen3-8B` thinking, `Qwen3-4B-Thinking`, or `Qwen3.5-4B`) with lower `kl_beta` (`0.01`-`0.02`) and higher learning rate (`1e-5`-`2e-5`).
- **If it clears Tier 1:** Run matched `arm1_control` and `arm2_nocert` arms on the same frozen inputs.
- **If it stalls too:** Revisit reward design, problem difficulty calibration, or model scale.

## 2. Public multi-tier receiver calibration on the Stage 4 204-item suite

Earlier internal Stage 3 calibration runs predated the 10-pair catalogs, 22 MacroDAG skeletons, Tier-0 clean schemas, and `--require-unsat-cert`, and used non-public model IDs.

- **Cheapest next test:** Run a fresh, strictly pre-frozen `study-folio` study (`receiver-calibration/01`) on public models covering the full 204-item L0/L2 suite (`explicit` and `latent` bridges) with `--require-unsat-cert`.

## 3. Bipartite Slack Ladder (Q14) for `L_min >= 9`

Lean 4 proves the Q14 Slack Ladder principle for all non-bipartite graphs and for all `n >= 1, L_min <= 7`. It also proves `L_min = 9` when the search first succeeds at `k = 5`. A check of more than 13,900 graphs found 0 counterexamples. The rest of the bipartite case with `L_min >= 9` remains open and reduces to `FwdNonempty`.

## 4. L3 prose extractor ceiling and multi-document composition

Single-shot `L3` `adapt()` + blind `extract()` passed a small smoke test. We have not tested it systematically on harder multi-document or long-context compositions (`L4+`).

## Not tested

- **Visual Suite theories** (`T4` `disjoint_paths`, `T5` `planar_layout`).
- **Non-Qwen RLVR model families** and larger (>8B) reasoning models.
- **Formal Lean 4 proof** of the `K_{1,1}` / `K_{1,2}` path-count formula `N_paths = 2(n-2)!`.
- **Direct integration** of `verify_alcuin_deadlock_certificate` into `theories/unsat_grading.py`.

## Closed

Do not restart these without a new reason (such as a different model class, new proof technique, or changed verification contract).

| Idea | Why it stopped |
|---|---|
| Further RLVR tuning on `Qwen/Qwen3-4B-Instruct-2507` | Five studies (`R01`-`R05`) all ended `FALSIFIED` / `H0`; study `05` triggered the pre-registered stop rule after hitting a 4B LP-dual ceiling with `kl=0.0010` |
| Shaped partial-credit UNSAT rewards (`0.10` format + `0.20` sat + `0.70` proof) | Induced a zero-CoT bluffing shortcut in `R01`: `false_unsat` rose `0.186 -> 0.314` and `cert_gaming_delta` worsened `0.500 -> 0.578` |
| Off-policy oracle-derived SFT warm-start on 4B Instruct | Collapsed forward chain-of-thought in `R02` (`74/204 -> 26/204`, ST UNSAT `20/80 -> 1/80`, meta-plan hijack in `96.1%` of outputs (need source revision)) while improving OOD `umwp_num` (`0.70 -> 0.72`) |
| Relying on `vLLM` LoRA hot-swap alone for RLVR checkpoint eval | Undercounted witness-schema bleed in study `04` (`3/10` vs `6/10` against merged `bf16` weights) |
| Per-`tau` Venn deadlock tiers (`Q19` completeness, `Q20` `tau=4`) | Superseded by Lean-proved Csorba Theorem 3.1 and exact polynomial-time s-t min-cut prefiltering |
| Non-bipartite `pair_exclusion` (`K_3`-seeded, odd cycles) | Breaks Koenig/Csorba polynomial-time prefiltering |
| Automorphism-orbit divisibility (`\|Aut(G)\| \| N_paths`) and PySR closed-form `N_paths` at `tau >= 2` | Falsified in E22 (`127/308` violations) (need source revision); PySR symbolic regression stalled |

## Keeping this list

Update this file in the same commit or pull request whenever a study ends. Add newly observed unsolved problems at the top and move settled dead-ends to [Closed](#closed) with links to the verified study results.
