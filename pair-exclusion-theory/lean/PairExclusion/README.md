# PairExclusion (Lean 4)

Lean 4 (`leanprover/lean4:v4.36.0`) and Mathlib (`v4.36.0`) formalization of:

- the bipartite `pair_exclusion` theory of Alcuin river-crossing puzzles
- Theorem 3.1 of Csorba, Hurkens, and Woeginger (2010/2012), which characterizes small-boat solvability for every `tau`, with its bipartite corollaries
- the soundness of `cspgen`'s deadlock certificate conditions
- the soundness of MacroDAG fan-out calibration

## Build and verify

You can check every proof on your own computer. Install [elan](https://github.com/leanprover/elan), the Lean version manager. It reads `lean-toolchain` and picks the right Lean version. Allow about 5 GB of free disk space, mostly for Lean itself.

Then run, from the repository root:

```bash
cd pair-exclusion-theory/lean/PairExclusion
lake exe cache get $(grep -rh '^import Mathlib\.' PairExclusion/ | awk '{print $2}' | sort -u)
lake build
lake env lean ../../graph/check_axioms.lean
```

The `cache get` step downloads the prebuilt parts of Mathlib that these proofs use, so you do not have to compile them. It lists the Mathlib modules named in our imports. Plain `lake exe cache get` also works, but it downloads all of Mathlib, which takes several more GB. The last command prints `AXIOM_CHECK_PASS` if every proof is complete and uses only the standard axioms. Do not skip it: `lake build` only warns about an unfinished proof (`sorry`), but this check fails.

These steps passed from a fresh clone on a Linux cloud machine. `lake build` prints a few harmless warnings, including two about an unused `try omega` in `TierA.lean`.

[check_axioms.lean](../../graph/check_axioms.lean) checks that every declaration in `PairExclusion` and `MacroDAGCalibration` depends only on the standard Lean axioms (`[propext, Classical.choice, Quot.sound]`). The sources contain no `sorry`, `admit`, `axiom`, or `native_decide`. `Tier23Soundness.lean` also has no `by decide` proof tactics. It uses `decide (...)` only as a `Bool` value inside terms.

## Modules

- [PairExclusion/Basic.lean](PairExclusion/Basic.lean): Core state machine (`State`, `Legal`, `Solves`, `Plan`, `IsLmin`), graph predicates (`Safe`, `IsVC`, `IsTau`, `Bipartite`, `CanSplit`), and cargo bookkeeping.
- [PairExclusion/TierA.lean](PairExclusion/TierA.lean): Parity (`lmin_odd`), capacity `< tau` unsolvability, capacity slack and floor, edgeless satellites, bipartite `2*tau <= n`, Venn count, and private matching indicator `nu_ij`.
- [PairExclusion/TierB.lean](PairExclusion/TierB.lean): Empty predation `L_min`, `K(1,1)` and `K(1,2)` `L_min` at `C = 1`, `K(1,k>=3)` unsolvability at `C = 1`, repaired bipartite split theorem (`bipartite_lmin_three_iff_canSplit`), and counterexamples.
- [PairExclusion/SlackLadder.lean](PairExclusion/SlackLadder.lean): Slack Ladder Principle reduction to `FwdNonempty`, non-bipartite closure, and `L_min <= 7` (`1 <= k <= 4`) closure.
- [PairExclusion/Deadlock.lean](PairExclusion/Deadlock.lean): Unconditional Tier 1 deadlock soundness (`tier1_soundness`, `tier1_core_one_sided`), generalized two-shuttle evacuation (`tau >= 1`), and `csorba_complete_bipartite`.
- [PairExclusion/Tier23Soundness.lean](PairExclusion/Tier23Soundness.lean): Unconditional Tier 2 and Tier 3 deadlock soundness (`tau = 3`, all `n` in `Nat`) and bipartite dual-scan sufficiency (`0 by decide` proof tactics, `0 native_decide`).
- [PairExclusion/MacroDAGCalibration.lean](PairExclusion/MacroDAGCalibration.lean): MacroDAG fan-out calibration soundness (namespace `MacroDAGCalibration`, not `PairExclusion`): exact integer inversion, mixed-sign fan-out interval existence and completeness, multi-hop upstream chain inversion (`solveChainUnsat_iff`), single-hop passive-relay single-UNSAT-unit isolation (`tc4_single_unsat_unit`), and `pair_exclusion` odd-parity alignment (`x >= 3` odd).
- [PairExclusion/CsorbaSmallBoat.lean](PairExclusion/CsorbaSmallBoat.lean): Csorba-Hurkens-Woeginger (2010/2012) Theorem 3.1 exact `tau`-uniform small-boat characterization (`CsorbaPartition`, `solvable_of_csorbaPartition`, `csorbaPartition_of_solvable`, `csorba_theorem_3_1`), multiple-MVC (`solvable_of_two_mvcs`), bipartite cross-MVC (`solvable_of_bipartite_cross_mvc`, `solvable_of_bipartite_not_safe_mvc`), and unique-independent-MVC (`unique_mvc_strict_hall`, `csorba_unique_independent_mvc_iff`) corollaries.
- [PairExclusion/DeadlockCertificate.lean](PairExclusion/DeadlockCertificate.lean): Soundness of flow certificates (`deadlock_certificate_sound`), exactness of the min-cut condition on bipartite graphs (`deadlock_iff_mincut`), the Csorba inequality for a core that need not cover the graph (`csorba_core_necessary`), two counterexamples (`tier3_needs_independent_core`, `naive_score_counterexample`), and the `k = 5` Slack Ladder rung (`lmin_nine_of_lowest_rung_five`).
- [PairExclusion.lean](PairExclusion.lean): Top-level module re-export.

## Source preservation

Every `.lean` file is pinned by SHA-256 in [theory_graph.json](../../graph/theory_graph.json). Most modules are byte-for-byte identical to the source audited before the migration. The exceptions are `DeadlockCertificate.lean` (new), `PairExclusion.lean` (one added import), `Basic.lean` (narrower imports), and `MacroDAGCalibration.lean` (narrower imports and three corrected comments). Some doc comments still use old paths:

- `theories/...` and `scripts/...` refer to [`cspgen` at commit `69d557d`](https://github.com/cspgen/cspgen/tree/69d557d).
- `experiments/summary/pair_exclusion_bipartite.md` is the structural draft from before the migration, and `experiments/pair_exclusion/structural/catalog_analysis.py` is its reference script. [theory_graph.json](../../graph/theory_graph.json) now holds their claims, reasoning, formulas, bug fixes, and witnesses.

## Related documents

- [pair-exclusion-theory/PAIR_EXCLUSION_OVERVIEW.md](../../PAIR_EXCLUSION_OVERVIEW.md): Plain-English overview and directory guide for `pair_exclusion`.
- [pair-exclusion-theory/graph/theory_graph.json](../../graph/theory_graph.json): Canonical Graph IR binding definitions, theorems, formulas, reasoning, witnesses, and `cspgen` references.
- [pair-exclusion-theory/docs/PAIR_EXCLUSION_THEOREMS_AND_PROOFS.md](../../docs/PAIR_EXCLUSION_THEOREMS_AND_PROOFS.md): Generated read-only theory view with standalone display formulas, numbered reasoning, worked example, and classification tables.
- [pair-exclusion-theory/docs/LEAN_VERIFICATION_AUDIT.md](../../docs/LEAN_VERIFICATION_AUDIT.md): Generated read-only audit, bug postmortem, and dependency graph.
- [docs/guides/macro_dag_guide.md](https://github.com/cspgen/cspgen/blob/69d557d/docs/guides/macro_dag_guide.md): MacroDAG calibration specification and Python implementation mapping in `cspgen` (`69d557d`).
