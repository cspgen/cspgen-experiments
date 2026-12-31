# Pair-Exclusion Theory

## In plain words

A farmer must move items across a river in a small boat, and certain pairs of items cannot be left together without the farmer. When can every item be moved safely, and how small can the boat be?

The boat must hold at least as many items as the smallest set that touches every forbidden pair (the minimum vertex cover, written `tau`). A boat of exactly that size is sometimes enough and sometimes not. This folder answers which: a theorem of Csorba, Hurkens, and Woeginger gives an exact condition, and we checked its proof by computer in Lean 4. When the items split into two groups with forbidden pairs only between the groups (a bipartite graph), the condition can be tested quickly. `cspgen` uses that test to discard impossible puzzles without searching. When the test rejects a puzzle, it can also write a certificate that a separate checker verifies. Lean proves that the conditions on a certificate are enough to show the puzzle is impossible. The Python code itself is checked against catalogs, not proved in Lean.

`cspgen` also had three older, partial rules for spotting impossible puzzles. Lean confirms that they never reject a solvable one. It also checks the arithmetic `cspgen` uses to link several puzzles into one. The proofs exposed four mistakes in our earlier drafts. We repaired all four and list them in [docs/LEAN_VERIFICATION_AUDIT.md](docs/LEAN_VERIFICATION_AUDIT.md).

One question is still open. We predict the fewest crossings with a limited search that skips plans with an empty forward trip (empty returns are fine). This is proved when the search first succeeds at nine crossings or fewer. For longer bipartite puzzles it matches every case we tried but is unproved. The next step is a speed comparison of the old rules and the exact test.

If prose and structured files differ, [graph/theory_graph.json](graph/theory_graph.json), [docs/PAIR_EXCLUSION_THEOREMS_AND_PROOFS.md](docs/PAIR_EXCLUSION_THEOREMS_AND_PROOFS.md), and [docs/LEAN_VERIFICATION_AUDIT.md](docs/LEAN_VERIFICATION_AUDIT.md) win.

## How this directory is organized

Structured facts live in plain JSON under `graph/` and human-readable views are exported to `docs/`:

| File | Role | Edit policy |
| --- | --- | --- |
| [graph/theory_graph.json](graph/theory_graph.json) | Canonical Graph IR holding definitions, theorems, formulas, proof reasoning steps, worked example, tables, bug fixes, code links, and dependencies (plain JSON, no custom syntax). | Source of truth |
| [graph/build_theory.py](graph/build_theory.py) | Pure-stdlib verifier and exporter. Checks DAG integrity, Lean file hashes, cited Lean symbol names, status rules, tactic hygiene, worked-example arithmetic, and 7-bit ASCII; renders both Markdown exports and optional HTML. It does not run Lean or compare prose with theorem statements. | Source code |
| [graph/check_axioms.lean](graph/check_axioms.lean) | Fails if any constant in the built Lean library uses an axiom outside the three standard ones. | Source code |
| [docs/PAIR_EXCLUSION_THEOREMS_AND_PROOFS.md](docs/PAIR_EXCLUSION_THEOREMS_AND_PROOFS.md) | Generated reading view with plain statements, standalone display equations, numbered reasoning steps, worked example, classification tables, and pipeline flowchart. | Read-only export (do not hand-edit) |
| [docs/LEAN_VERIFICATION_AUDIT.md](docs/LEAN_VERIFICATION_AUDIT.md) | Generated verification view with claim matrix, bug postmortem, dependency diagram, and Lean module inventory. | Read-only export (do not hand-edit) |
| [lean/PairExclusion/](lean/PairExclusion/README.md) | Lean 4 and Mathlib formalization, with each file pinned by SHA-256 in the Graph IR. | Audited source |

## Common commands

Verify the Graph IR, Lean file hashes and symbol names, and both generated Markdown exports (`docs/PAIR_EXCLUSION_THEOREMS_AND_PROOFS.md` and `docs/LEAN_VERIFICATION_AUDIT.md`):

```bash
python3 pair-exclusion-theory/graph/build_theory.py --check
```

Regenerate `docs/PAIR_EXCLUSION_THEOREMS_AND_PROOFS.md` and `docs/LEAN_VERIFICATION_AUDIT.md` after updating `graph/theory_graph.json`:

```bash
python3 pair-exclusion-theory/graph/build_theory.py --write
```

Build the proofs and check their axioms (see the [setup notes](lean/PairExclusion/README.md#build-and-verify) first):

```bash
cd pair-exclusion-theory/lean/PairExclusion
lake exe cache get $(grep -rh '^import Mathlib\.' PairExclusion/ | awk '{print $2}' | sort -u)
lake build
lake env lean ../../graph/check_axioms.lean
```

Build a self-contained offline HTML claim and dependency viewer (put local previews under gitignored `scratch/`):

```bash
python3 pair-exclusion-theory/graph/build_theory.py --html scratch/pair_exclusion_viewer.html
```
