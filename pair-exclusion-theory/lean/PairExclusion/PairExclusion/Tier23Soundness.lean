import PairExclusion.Deadlock

/-!
# Unconditional Tier 2 & Tier 3 Soundness (All `n ∈ ℕ`)

Proves unconditionally for ALL finite vertex types `V` (all `n ∈ ℕ`) and ALL graphs `G`
with an independent 3-hub core `{h1, h2, h3}` (`Safe G {h1, h2, h3}`):

1. `tier2_soundness`: `Tier2Fires G h1 h2 h3 → ¬ Solvable G 3`.
2. `tier3_soundness`: `Tier3Fires G h1 h2 h3 → ¬ Solvable G 3`.

## Proof Architecture

1. **Count-Space Quotient (`ZoneSystem`, `QState`, `QStep`, `quot_unsat`):**
   Given 3 distinct hubs `h1, h2, h3` and 7 pairwise-disjoint satellite zones `W0..W6`
   (corresponding to Venn zones `k3, s12, s23, s13, p1, p2, p3`) disjoint from `{h1, h2, h3}`,
   every puzzle state projects to a quotient state tracking the bank of the escort, the 3 hubs,
   and the right-bank counts `r0..r6`. Any inductive invariant separating `QInit` from `QGoal`
   proves `¬ Solvable G 3`.
2. **Closed-Form Invariants for All 10 Minimal Cores:**
   * `inv3_unsat`: `∑ r ≤ 3 ∧ (escL → QSafeR)` handles all 8 minimal cores with `max_sats_R = 3`
     (and all their `S₃` permutations) uniformly from 6 symmetric linear inequalities (`Inv3Cond`).
   * `inv8_core8_unsat`: `∑ r ≤ 4 ∧ degR(h1), degR(h2), degR(h3) ≤ 3 ∧ (escL → QSafeR)` handles
     the symmetric core `(2, 1, 1, 1, 1, 1, 1)`.
   * `inv4_core9_unsat`: `∑ r ≤ 4 ∧ (escL → QSafeR)` handles the symmetric core `(0, 3, 3, 3, 0, 0, 0)`.
3. **`k3 ≥ 4` Reduction to `tier1_soundness`:**
   `Tier3Fires` implies `k3 ≤ 3`. For `k3 ≥ 4`, `Tier2Fires` yields a private matching `M` with
   `k3 + M.card ≥ 7`, discharging `¬ Solvable G 3` via `tier1_soundness`.
4. **`k3 ≤ 3` Arithmetic Dominance:**
   Pure linear arithmetic (up to `S₃` symmetry on 7-tuples of `ℕ`) shows every `(Tier2 ∨ Tier3)`
   vector with `k3 ≤ 3` dominates `(0, 3, 3, 3, 0, 0, 0)`, `(2, 1, 1, 1, 1, 1, 1)`, or a vector
   satisfying `Inv3Cond`. Extracting exact-size subsets via `Finset.exists_subset_card_eq`
   completes the proof.
-/

namespace PairExclusion

open Finset

variable {V : Type*} [Fintype V] [DecidableEq V]

/-! ## 1. Count-Space Quotient (`ZoneSystem`, `QState`, `QStep`, `quot_unsat`) -/

/-- Three distinct hubs and 7 pairwise-disjoint satellite zones (disjoint from the 3 hubs)
carrying the mandatory hub-satellite edges of the 7 Venn zones
`(k3, s12, s23, s13, p1, p2, p3)`. Extra edges elsewhere in `G` are permitted. -/
structure ZoneSystem (G : SimpleGraph V) where
  h1 : V
  h2 : V
  h3 : V
  h12 : h1 ≠ h2
  h13 : h1 ≠ h3
  h23 : h2 ≠ h3
  W0 : Finset V -- k3  : adj h1, h2, h3
  W1 : Finset V -- s12 : adj h1, h2
  W2 : Finset V -- s23 : adj h2, h3
  W3 : Finset V -- s13 : adj h1, h3
  W4 : Finset V -- p1  : adj h1
  W5 : Finset V -- p2  : adj h2
  W6 : Finset V -- p3  : adj h3
  h1_not : h1 ∉ W0 ∧ h1 ∉ W1 ∧ h1 ∉ W2 ∧ h1 ∉ W3 ∧ h1 ∉ W4 ∧ h1 ∉ W5 ∧ h1 ∉ W6
  h2_not : h2 ∉ W0 ∧ h2 ∉ W1 ∧ h2 ∉ W2 ∧ h2 ∉ W3 ∧ h2 ∉ W4 ∧ h2 ∉ W5 ∧ h2 ∉ W6
  h3_not : h3 ∉ W0 ∧ h3 ∉ W1 ∧ h3 ∉ W2 ∧ h3 ∉ W3 ∧ h3 ∉ W4 ∧ h3 ∉ W5 ∧ h3 ∉ W6
  disj01 : Disjoint W0 W1
  disj02 : Disjoint W0 W2
  disj03 : Disjoint W0 W3
  disj04 : Disjoint W0 W4
  disj05 : Disjoint W0 W5
  disj06 : Disjoint W0 W6
  disj12 : Disjoint W1 W2
  disj13 : Disjoint W1 W3
  disj14 : Disjoint W1 W4
  disj15 : Disjoint W1 W5
  disj16 : Disjoint W1 W6
  disj23 : Disjoint W2 W3
  disj24 : Disjoint W2 W4
  disj25 : Disjoint W2 W5
  disj26 : Disjoint W2 W6
  disj34 : Disjoint W3 W4
  disj35 : Disjoint W3 W5
  disj36 : Disjoint W3 W6
  disj45 : Disjoint W4 W5
  disj46 : Disjoint W4 W6
  disj56 : Disjoint W5 W6
  adj0 : ∀ x ∈ W0, G.Adj h1 x ∧ G.Adj h2 x ∧ G.Adj h3 x
  adj1 : ∀ x ∈ W1, G.Adj h1 x ∧ G.Adj h2 x
  adj2 : ∀ x ∈ W2, G.Adj h2 x ∧ G.Adj h3 x
  adj3 : ∀ x ∈ W3, G.Adj h1 x ∧ G.Adj h3 x
  adj4 : ∀ x ∈ W4, G.Adj h1 x
  adj5 : ∀ x ∈ W5, G.Adj h2 x
  adj6 : ∀ x ∈ W6, G.Adj h3 x

omit [Fintype V] [DecidableEq V] in
/-- Shrink each zone `W_j` of a `ZoneSystem` to an exact target cardinality `v_j ≤ W_j.card`. -/
private lemma ZoneSystem.shrink {G : SimpleGraph V} (zs : ZoneSystem G)
    (v0 v1 v2 v3 v4 v5 v6 : ℕ)
    (hv0 : v0 ≤ zs.W0.card) (hv1 : v1 ≤ zs.W1.card) (hv2 : v2 ≤ zs.W2.card)
    (hv3 : v3 ≤ zs.W3.card) (hv4 : v4 ≤ zs.W4.card) (hv5 : v5 ≤ zs.W5.card)
    (hv6 : v6 ≤ zs.W6.card) :
    ∃ zs' : ZoneSystem G,
      zs'.W0.card = v0 ∧ zs'.W1.card = v1 ∧ zs'.W2.card = v2 ∧ zs'.W3.card = v3 ∧
      zs'.W4.card = v4 ∧ zs'.W5.card = v5 ∧ zs'.W6.card = v6 := by
  obtain ⟨U0, hU0s, hU0c⟩ := Finset.exists_subset_card_eq hv0
  obtain ⟨U1, hU1s, hU1c⟩ := Finset.exists_subset_card_eq hv1
  obtain ⟨U2, hU2s, hU2c⟩ := Finset.exists_subset_card_eq hv2
  obtain ⟨U3, hU3s, hU3c⟩ := Finset.exists_subset_card_eq hv3
  obtain ⟨U4, hU4s, hU4c⟩ := Finset.exists_subset_card_eq hv4
  obtain ⟨U5, hU5s, hU5c⟩ := Finset.exists_subset_card_eq hv5
  obtain ⟨U6, hU6s, hU6c⟩ := Finset.exists_subset_card_eq hv6
  refine ⟨{
    h1 := zs.h1, h2 := zs.h2, h3 := zs.h3
    h12 := zs.h12, h13 := zs.h13, h23 := zs.h23
    W0 := U0, W1 := U1, W2 := U2, W3 := U3, W4 := U4, W5 := U5, W6 := U6
    h1_not := ⟨fun h => zs.h1_not.1 (hU0s h), fun h => zs.h1_not.2.1 (hU1s h),
      fun h => zs.h1_not.2.2.1 (hU2s h), fun h => zs.h1_not.2.2.2.1 (hU3s h),
      fun h => zs.h1_not.2.2.2.2.1 (hU4s h), fun h => zs.h1_not.2.2.2.2.2.1 (hU5s h),
      fun h => zs.h1_not.2.2.2.2.2.2 (hU6s h)⟩
    h2_not := ⟨fun h => zs.h2_not.1 (hU0s h), fun h => zs.h2_not.2.1 (hU1s h),
      fun h => zs.h2_not.2.2.1 (hU2s h), fun h => zs.h2_not.2.2.2.1 (hU3s h),
      fun h => zs.h2_not.2.2.2.2.1 (hU4s h), fun h => zs.h2_not.2.2.2.2.2.1 (hU5s h),
      fun h => zs.h2_not.2.2.2.2.2.2 (hU6s h)⟩
    h3_not := ⟨fun h => zs.h3_not.1 (hU0s h), fun h => zs.h3_not.2.1 (hU1s h),
      fun h => zs.h3_not.2.2.1 (hU2s h), fun h => zs.h3_not.2.2.2.1 (hU3s h),
      fun h => zs.h3_not.2.2.2.2.1 (hU4s h), fun h => zs.h3_not.2.2.2.2.2.1 (hU5s h),
      fun h => zs.h3_not.2.2.2.2.2.2 (hU6s h)⟩
    disj01 := Disjoint.mono hU0s hU1s zs.disj01
    disj02 := Disjoint.mono hU0s hU2s zs.disj02
    disj03 := Disjoint.mono hU0s hU3s zs.disj03
    disj04 := Disjoint.mono hU0s hU4s zs.disj04
    disj05 := Disjoint.mono hU0s hU5s zs.disj05
    disj06 := Disjoint.mono hU0s hU6s zs.disj06
    disj12 := Disjoint.mono hU1s hU2s zs.disj12
    disj13 := Disjoint.mono hU1s hU3s zs.disj13
    disj14 := Disjoint.mono hU1s hU4s zs.disj14
    disj15 := Disjoint.mono hU1s hU5s zs.disj15
    disj16 := Disjoint.mono hU1s hU6s zs.disj16
    disj23 := Disjoint.mono hU2s hU3s zs.disj23
    disj24 := Disjoint.mono hU2s hU4s zs.disj24
    disj25 := Disjoint.mono hU2s hU5s zs.disj25
    disj26 := Disjoint.mono hU2s hU6s zs.disj26
    disj34 := Disjoint.mono hU3s hU4s zs.disj34
    disj35 := Disjoint.mono hU3s hU5s zs.disj35
    disj36 := Disjoint.mono hU3s hU6s zs.disj36
    disj45 := Disjoint.mono hU4s hU5s zs.disj45
    disj46 := Disjoint.mono hU4s hU6s zs.disj46
    disj56 := Disjoint.mono hU5s hU6s zs.disj56
    adj0 := fun x hx => zs.adj0 x (hU0s hx)
    adj1 := fun x hx => zs.adj1 x (hU1s hx)
    adj2 := fun x hx => zs.adj2 x (hU2s hx)
    adj3 := fun x hx => zs.adj3 x (hU3s hx)
    adj4 := fun x hx => zs.adj4 x (hU4s hx)
    adj5 := fun x hx => zs.adj5 x (hU5s hx)
    adj6 := fun x hx => zs.adj6 x (hU6s hx)
  }, hU0c, hU1c, hU2c, hU3c, hU4c, hU5c, hU6c⟩

/-- Count-space quotient state tracking escort bank, 3 hub banks, and right-bank zone counts. -/
structure QState where
  escL : Bool
  h1L : Bool
  h2L : Bool
  h3L : Bool
  r0 : ℕ
  r1 : ℕ
  r2 : ℕ
  r3 : ℕ
  r4 : ℕ
  r5 : ℕ
  r6 : ℕ

/-- Initial quotient state: escort and all hubs on `L`, all right-bank counts `0`. -/
def QInit : QState := ⟨true, true, true, true, 0, 0, 0, 0, 0, 0, 0⟩

/-- Goal quotient state for zone capacities `v0..v6`. -/
def QGoal (v0 v1 v2 v3 v4 v5 v6 : ℕ) : QState :=
  ⟨false, false, false, false, v0, v1, v2, v3, v4, v5, v6⟩

/-- Right-bank safety in count space: any hub on `R` has 0 adjacent satellites on `R`. -/
def QSafeR (q : QState) : Prop :=
  (q.h1L = false → q.r0 = 0 ∧ q.r1 = 0 ∧ q.r3 = 0 ∧ q.r4 = 0) ∧
  (q.h2L = false → q.r0 = 0 ∧ q.r1 = 0 ∧ q.r2 = 0 ∧ q.r5 = 0) ∧
  (q.h3L = false → q.r0 = 0 ∧ q.r2 = 0 ∧ q.r3 = 0 ∧ q.r6 = 0)

/-- Left-bank safety in count space: any hub on `L` has all adjacent satellites on `R`. -/
def QSafeL (v0 v1 v2 v3 v4 v5 v6 : ℕ) (q : QState) : Prop :=
  (q.h1L = true → q.r0 = v0 ∧ q.r1 = v1 ∧ q.r3 = v3 ∧ q.r4 = v4) ∧
  (q.h2L = true → q.r0 = v0 ∧ q.r1 = v1 ∧ q.r2 = v2 ∧ q.r5 = v5) ∧
  (q.h3L = true → q.r0 = v0 ∧ q.r2 = v2 ∧ q.r3 = v3 ∧ q.r6 = v6)

/-- Capacity bounds on right-bank counts. -/
def QBounded (v0 v1 v2 v3 v4 v5 v6 : ℕ) (q : QState) : Prop :=
  q.r0 ≤ v0 ∧ q.r1 ≤ v1 ∧ q.r2 ≤ v2 ∧ q.r3 ≤ v3 ∧ q.r4 ≤ v4 ∧ q.r5 ≤ v5 ∧ q.r6 ≤ v6

/-- Abstract quotient transition induced by any `Legal G 3` step. -/
def QStep (v0 v1 v2 v3 v4 v5 v6 : ℕ) (q q' : QState) : Prop :=
  if q.escL = true then
    q'.escL = false ∧
    QSafeL v0 v1 v2 v3 v4 v5 v6 q' ∧
    QBounded v0 v1 v2 v3 v4 v5 v6 q' ∧
    (q'.h1L = true → q.h1L = true) ∧
    (q'.h2L = true → q.h2L = true) ∧
    (q'.h3L = true → q.h3L = true) ∧
    q.r0 ≤ q'.r0 ∧ q.r1 ≤ q'.r1 ∧ q.r2 ≤ q'.r2 ∧ q.r3 ≤ q'.r3 ∧
    q.r4 ≤ q'.r4 ∧ q.r5 ≤ q'.r5 ∧ q.r6 ≤ q'.r6 ∧
    (if q.h1L = true ∧ q'.h1L = false then 1 else 0) +
    (if q.h2L = true ∧ q'.h2L = false then 1 else 0) +
    (if q.h3L = true ∧ q'.h3L = false then 1 else 0) +
    (q'.r0 - q.r0) + (q'.r1 - q.r1) + (q'.r2 - q.r2) + (q'.r3 - q.r3) +
    (q'.r4 - q.r4) + (q'.r5 - q.r5) + (q'.r6 - q.r6) ≤ 3
  else
    q'.escL = true ∧
    QSafeR q' ∧
    q'.r0 ≤ q.r0 ∧ q'.r1 ≤ q.r1 ∧ q'.r2 ≤ q.r2 ∧ q'.r3 ≤ q.r3 ∧
    q'.r4 ≤ q.r4 ∧ q'.r5 ≤ q.r5 ∧ q'.r6 ≤ q.r6

/-- Project a concrete puzzle state to its quotient state. -/
def ZoneSystem.proj {G : SimpleGraph V} (zs : ZoneSystem G) (s : State V) : QState :=
  { escL := s.escL
    h1L := decide (zs.h1 ∈ s.left)
    h2L := decide (zs.h2 ∈ s.left)
    h3L := decide (zs.h3 ∈ s.left)
    r0 := (zs.W0 \ s.left).card
    r1 := (zs.W1 \ s.left).card
    r2 := (zs.W2 \ s.left).card
    r3 := (zs.W3 \ s.left).card
    r4 := (zs.W4 \ s.left).card
    r5 := (zs.W5 \ s.left).card
    r6 := (zs.W6 \ s.left).card }

private lemma ZoneSystem.proj_init {G : SimpleGraph V} (zs : ZoneSystem G) :
    zs.proj (State.init : State V) = QInit := by
  simp [ZoneSystem.proj, State.init, QInit]

omit [Fintype V] in
private lemma ZoneSystem.proj_goal {G : SimpleGraph V} (zs : ZoneSystem G)
    (s : State V) (hl : s.left = ∅) (he : s.escL = false) :
    zs.proj s = QGoal zs.W0.card zs.W1.card zs.W2.card zs.W3.card zs.W4.card zs.W5.card zs.W6.card := by
  simp [ZoneSystem.proj, QGoal, hl, he]

omit [Fintype V] in
private lemma card_sdiff_sdiff_eq (W L S : Finset V) (hSL : S ⊆ L) :
    (W \ (L \ S)).card = (W \ L).card + (S ∩ W).card := by
  have heq : W \ (L \ S) = (W \ L) ∪ (S ∩ W) := by
    ext x
    simp only [mem_sdiff, mem_union, mem_inter]
    constructor
    · rintro ⟨hxW, hxnot⟩
      by_cases hxL : x ∈ L
      · right
        exact ⟨by_contra fun hxS => hxnot ⟨hxL, hxS⟩, hxW⟩
      · left; exact ⟨hxW, hxL⟩
    · rintro (⟨hxW, hxL⟩ | ⟨hxS, hxW⟩)
      · exact ⟨hxW, fun h => hxL h.1⟩
      · exact ⟨hxW, fun h => h.2 hxS⟩
  have hdisj : Disjoint (W \ L) (S ∩ W) := by
    rw [Finset.disjoint_left]
    intro x h1 h2
    exact (mem_sdiff.mp h1).2 (hSL (mem_inter.mp h2).1)
  rw [heq, Finset.card_union_of_disjoint hdisj]

private lemma safeR_zone_zero {G : SimpleGraph V} {h : V} {W L : Finset V}
    (hsafe : Safe G (univ \ L)) (hh : h ∉ L) (hadj : ∀ x ∈ W, G.Adj h x) :
    (W \ L).card = 0 := by
  rw [Finset.card_eq_zero, Finset.eq_empty_iff_forall_notMem]
  intro x hx
  rw [mem_sdiff] at hx
  exact hsafe h (mem_sdiff.mpr ⟨mem_univ h, hh⟩) x (mem_sdiff.mpr ⟨mem_univ x, hx.2⟩) (hadj x hx.1)

omit [Fintype V] in
private lemma safeL_zone_full {G : SimpleGraph V} {h : V} {W L : Finset V}
    (hsafe : Safe G L) (hh : h ∈ L) (hadj : ∀ x ∈ W, G.Adj h x) :
    (W \ L).card = W.card := by
  have heq : W \ L = W := by
    ext x
    simp only [mem_sdiff, and_iff_left_iff_imp]
    intro hxW hxL
    exact hsafe h hh x hxL (hadj x hxW)
  rw [heq]

omit [Fintype V] in
private lemma card_sdiff_union_le (W L S : Finset V) :
    (W \ (L ∪ S)).card ≤ (W \ L).card := by
  refine Finset.card_le_card ?_
  intro x hx
  simp only [mem_sdiff, mem_union, not_or] at hx ⊢
  exact ⟨hx.1, hx.2.1⟩

private lemma ZoneSystem.proj_step {G : SimpleGraph V} (zs : ZoneSystem G)
    (s : State V) (S : Finset V) (hleg : Legal G 3 s S) :
    QStep zs.W0.card zs.W1.card zs.W2.card zs.W3.card zs.W4.card zs.W5.card zs.W6.card
      (zs.proj s) (zs.proj (s.move S)) := by
  rcases hleg with ⟨hsub, hcard, hsafe⟩
  cases he : s.escL
  · -- Return crossing: escL = false → true
    have hhere : s.here = univ \ s.left := by simp [State.here, he]
    have hmove : s.move S = ⟨s.left ∪ S, true⟩ := by simp [State.move, he]
    rw [hhere] at hsafe
    have hsafeR' : Safe G (univ \ (s.left ∪ S)) := by
      intro u hu v hv huv
      simp only [mem_sdiff, mem_univ, true_and, mem_union, not_or] at hu hv
      exact hsafe u (mem_sdiff.mpr ⟨mem_sdiff.mpr ⟨mem_univ u, hu.1⟩, hu.2⟩)
                  v (mem_sdiff.mpr ⟨mem_sdiff.mpr ⟨mem_univ v, hv.1⟩, hv.2⟩) huv
    simp only [QStep, ZoneSystem.proj, he, Bool.false_eq_true, ↓reduceIte, hmove]
    refine ⟨trivial, ?_, card_sdiff_union_le _ _ _, card_sdiff_union_le _ _ _,
      card_sdiff_union_le _ _ _, card_sdiff_union_le _ _ _, card_sdiff_union_le _ _ _,
      card_sdiff_union_le _ _ _, card_sdiff_union_le _ _ _⟩
    refine ⟨fun hh => ?_, fun hh => ?_, fun hh => ?_⟩
    · simp only [decide_eq_false_iff_not] at hh
      exact ⟨safeR_zone_zero hsafeR' hh (fun x hx => (zs.adj0 x hx).1),
             safeR_zone_zero hsafeR' hh (fun x hx => (zs.adj1 x hx).1),
             safeR_zone_zero hsafeR' hh (fun x hx => (zs.adj3 x hx).1),
             safeR_zone_zero hsafeR' hh (fun x hx => zs.adj4 x hx)⟩
    · simp only [decide_eq_false_iff_not] at hh
      exact ⟨safeR_zone_zero hsafeR' hh (fun x hx => (zs.adj0 x hx).2.1),
             safeR_zone_zero hsafeR' hh (fun x hx => (zs.adj1 x hx).2),
             safeR_zone_zero hsafeR' hh (fun x hx => (zs.adj2 x hx).1),
             safeR_zone_zero hsafeR' hh (fun x hx => zs.adj5 x hx)⟩
    · simp only [decide_eq_false_iff_not] at hh
      exact ⟨safeR_zone_zero hsafeR' hh (fun x hx => (zs.adj0 x hx).2.2),
             safeR_zone_zero hsafeR' hh (fun x hx => (zs.adj2 x hx).2),
             safeR_zone_zero hsafeR' hh (fun x hx => (zs.adj3 x hx).2),
             safeR_zone_zero hsafeR' hh (fun x hx => zs.adj6 x hx)⟩
  · -- Forward crossing: escL = true → false
    have hhere : s.here = s.left := by simp [State.here, he]
    have hmove : s.move S = ⟨s.left \ S, false⟩ := by simp [State.move, he]
    rw [hhere] at hsub hsafe
    simp only [QStep, ZoneSystem.proj, he, ↓reduceIte, hmove]
    have h0 := card_sdiff_sdiff_eq zs.W0 s.left S hsub
    have h1 := card_sdiff_sdiff_eq zs.W1 s.left S hsub
    have h2 := card_sdiff_sdiff_eq zs.W2 s.left S hsub
    have h3 := card_sdiff_sdiff_eq zs.W3 s.left S hsub
    have h4 := card_sdiff_sdiff_eq zs.W4 s.left S hsub
    have h5 := card_sdiff_sdiff_eq zs.W5 s.left S hsub
    have h6 := card_sdiff_sdiff_eq zs.W6 s.left S hsub
    refine ⟨trivial, ?_, ?_, ?_, ?_, ?_,
      by omega, by omega, by omega, by omega, by omega, by omega, by omega, ?_⟩
    · refine ⟨fun hh => ?_, fun hh => ?_, fun hh => ?_⟩
      · simp only [decide_eq_true_eq] at hh
        exact ⟨safeL_zone_full hsafe hh (fun x hx => (zs.adj0 x hx).1),
               safeL_zone_full hsafe hh (fun x hx => (zs.adj1 x hx).1),
               safeL_zone_full hsafe hh (fun x hx => (zs.adj3 x hx).1),
               safeL_zone_full hsafe hh (fun x hx => zs.adj4 x hx)⟩
      · simp only [decide_eq_true_eq] at hh
        exact ⟨safeL_zone_full hsafe hh (fun x hx => (zs.adj0 x hx).2.1),
               safeL_zone_full hsafe hh (fun x hx => (zs.adj1 x hx).2),
               safeL_zone_full hsafe hh (fun x hx => (zs.adj2 x hx).1),
               safeL_zone_full hsafe hh (fun x hx => zs.adj5 x hx)⟩
      · simp only [decide_eq_true_eq] at hh
        exact ⟨safeL_zone_full hsafe hh (fun x hx => (zs.adj0 x hx).2.2),
               safeL_zone_full hsafe hh (fun x hx => (zs.adj2 x hx).2),
               safeL_zone_full hsafe hh (fun x hx => (zs.adj3 x hx).2),
               safeL_zone_full hsafe hh (fun x hx => zs.adj6 x hx)⟩
    · exact ⟨Finset.card_le_card Finset.sdiff_subset, Finset.card_le_card Finset.sdiff_subset,
        Finset.card_le_card Finset.sdiff_subset, Finset.card_le_card Finset.sdiff_subset,
        Finset.card_le_card Finset.sdiff_subset, Finset.card_le_card Finset.sdiff_subset,
        Finset.card_le_card Finset.sdiff_subset⟩
    · intro hh; simp only [decide_eq_true_eq, mem_sdiff] at hh ⊢; exact hh.1
    · intro hh; simp only [decide_eq_true_eq, mem_sdiff] at hh ⊢; exact hh.1
    · intro hh; simp only [decide_eq_true_eq, mem_sdiff] at hh ⊢; exact hh.1
    · -- Capacity bound: moved hubs + moved satellites in W0..W6 are pairwise disjoint subsets of S
      let A1 : Finset V := S ∩ {zs.h1}
      let A2 : Finset V := S ∩ {zs.h2}
      let A3 : Finset V := S ∩ {zs.h3}
      let B0 : Finset V := S ∩ zs.W0
      let B1 : Finset V := S ∩ zs.W1
      let B2 : Finset V := S ∩ zs.W2
      let B3 : Finset V := S ∩ zs.W3
      let B4 : Finset V := S ∩ zs.W4
      let B5 : Finset V := S ∩ zs.W5
      let B6 : Finset V := S ∩ zs.W6
      have hA1 : (if decide (zs.h1 ∈ s.left) = true ∧ decide (zs.h1 ∈ s.left \ S) = false then 1 else 0) ≤ A1.card := by
        split_ifs with h
        · simp only [decide_eq_true_eq, decide_eq_false_iff_not, mem_sdiff, not_and, not_not] at h
          have hmem : zs.h1 ∈ A1 := mem_inter.mpr ⟨h.2 h.1, mem_singleton_self _⟩
          exact Finset.card_pos.mpr ⟨zs.h1, hmem⟩
        · exact Nat.zero_le _
      have hA2 : (if decide (zs.h2 ∈ s.left) = true ∧ decide (zs.h2 ∈ s.left \ S) = false then 1 else 0) ≤ A2.card := by
        split_ifs with h
        · simp only [decide_eq_true_eq, decide_eq_false_iff_not, mem_sdiff, not_and, not_not] at h
          have hmem : zs.h2 ∈ A2 := mem_inter.mpr ⟨h.2 h.1, mem_singleton_self _⟩
          exact Finset.card_pos.mpr ⟨zs.h2, hmem⟩
        · exact Nat.zero_le _
      have hA3 : (if decide (zs.h3 ∈ s.left) = true ∧ decide (zs.h3 ∈ s.left \ S) = false then 1 else 0) ≤ A3.card := by
        split_ifs with h
        · simp only [decide_eq_true_eq, decide_eq_false_iff_not, mem_sdiff, not_and, not_not] at h
          have hmem : zs.h3 ∈ A3 := mem_inter.mpr ⟨h.2 h.1, mem_singleton_self _⟩
          exact Finset.card_pos.mpr ⟨zs.h3, hmem⟩
        · exact Nat.zero_le _
      -- Pairwise disjointness of the 10 pieces inside S
      have hdisj_h1 : ∀ W : Finset V, zs.h1 ∉ W → Disjoint A1 (S ∩ W) := fun W hW =>
        Finset.disjoint_left.mpr fun x h1 h2 => by
          rw [mem_inter, mem_singleton] at h1; rw [mem_inter] at h2; exact hW (h1.2 ▸ h2.2)
      have hdisj_h2 : ∀ W : Finset V, zs.h2 ∉ W → Disjoint A2 (S ∩ W) := fun W hW =>
        Finset.disjoint_left.mpr fun x h1 h2 => by
          rw [mem_inter, mem_singleton] at h1; rw [mem_inter] at h2; exact hW (h1.2 ▸ h2.2)
      have hdisj_h3 : ∀ W : Finset V, zs.h3 ∉ W → Disjoint A3 (S ∩ W) := fun W hW =>
        Finset.disjoint_left.mpr fun x h1 h2 => by
          rw [mem_inter, mem_singleton] at h1; rw [mem_inter] at h2; exact hW (h1.2 ▸ h2.2)
      have hdisj_WW : ∀ {U W : Finset V}, Disjoint U W → Disjoint (S ∩ U) (S ∩ W) :=
        fun h => Disjoint.mono Finset.inter_subset_right Finset.inter_subset_right h
      have hA12 : Disjoint A1 A2 :=
        Finset.disjoint_left.mpr fun x h1 h2 => by
          rw [mem_inter, mem_singleton] at h1 h2; exact zs.h12 (h1.2.symm.trans h2.2)
      have hA13 : Disjoint A1 A3 :=
        Finset.disjoint_left.mpr fun x h1 h2 => by
          rw [mem_inter, mem_singleton] at h1 h2; exact zs.h13 (h1.2.symm.trans h2.2)
      have hA23 : Disjoint A2 A3 :=
        Finset.disjoint_left.mpr fun x h1 h2 => by
          rw [mem_inter, mem_singleton] at h1 h2; exact zs.h23 (h1.2.symm.trans h2.2)
      have hsubS : A1 ∪ A2 ∪ A3 ∪ B0 ∪ B1 ∪ B2 ∪ B3 ∪ B4 ∪ B5 ∪ B6 ⊆ S := by
        refine Finset.union_subset (Finset.union_subset (Finset.union_subset (Finset.union_subset
          (Finset.union_subset (Finset.union_subset (Finset.union_subset (Finset.union_subset
          (Finset.union_subset Finset.inter_subset_left Finset.inter_subset_left)
          Finset.inter_subset_left) Finset.inter_subset_left) Finset.inter_subset_left)
          Finset.inter_subset_left) Finset.inter_subset_left) Finset.inter_subset_left)
          Finset.inter_subset_left) Finset.inter_subset_left
      have hcardU := (Finset.card_le_card hsubS).trans hcard
      rw [Finset.card_union_of_disjoint (by dsimp only [B0, B1, B2, B3, B4, B5, B6]; simp [
            hdisj_h1 _ zs.h1_not.2.2.2.2.2.2, hdisj_h2 _ zs.h2_not.2.2.2.2.2.2,
            hdisj_h3 _ zs.h3_not.2.2.2.2.2.2, hdisj_WW zs.disj06, hdisj_WW zs.disj16,
            hdisj_WW zs.disj26, hdisj_WW zs.disj36, hdisj_WW zs.disj46, hdisj_WW zs.disj56]),
          Finset.card_union_of_disjoint (by dsimp only [B0, B1, B2, B3, B4, B5]; simp [
            hdisj_h1 _ zs.h1_not.2.2.2.2.2.1, hdisj_h2 _ zs.h2_not.2.2.2.2.2.1,
            hdisj_h3 _ zs.h3_not.2.2.2.2.2.1, hdisj_WW zs.disj05, hdisj_WW zs.disj15,
            hdisj_WW zs.disj25, hdisj_WW zs.disj35, hdisj_WW zs.disj45]),
          Finset.card_union_of_disjoint (by dsimp only [B0, B1, B2, B3, B4]; simp [
            hdisj_h1 _ zs.h1_not.2.2.2.2.1, hdisj_h2 _ zs.h2_not.2.2.2.2.1,
            hdisj_h3 _ zs.h3_not.2.2.2.2.1, hdisj_WW zs.disj04, hdisj_WW zs.disj14,
            hdisj_WW zs.disj24, hdisj_WW zs.disj34]),
          Finset.card_union_of_disjoint (by dsimp only [B0, B1, B2, B3]; simp [
            hdisj_h1 _ zs.h1_not.2.2.2.1, hdisj_h2 _ zs.h2_not.2.2.2.1,
            hdisj_h3 _ zs.h3_not.2.2.2.1, hdisj_WW zs.disj03, hdisj_WW zs.disj13,
            hdisj_WW zs.disj23]),
          Finset.card_union_of_disjoint (by dsimp only [B0, B1, B2]; simp [
            hdisj_h1 _ zs.h1_not.2.2.1, hdisj_h2 _ zs.h2_not.2.2.1,
            hdisj_h3 _ zs.h3_not.2.2.1, hdisj_WW zs.disj02, hdisj_WW zs.disj12]),
          Finset.card_union_of_disjoint (by dsimp only [B0, B1]; simp [
            hdisj_h1 _ zs.h1_not.2.1, hdisj_h2 _ zs.h2_not.2.1,
            hdisj_h3 _ zs.h3_not.2.1, hdisj_WW zs.disj01]),
          Finset.card_union_of_disjoint (by dsimp only [B0]; simp [
            hdisj_h1 _ zs.h1_not.1, hdisj_h2 _ zs.h2_not.1, hdisj_h3 _ zs.h3_not.1]),
          Finset.card_union_of_disjoint (by simp [hA13, hA23]),
          Finset.card_union_of_disjoint hA12] at hcardU
      dsimp only [A1, A2, A3, B0, B1, B2, B3, B4, B5, B6] at hcardU hA1 hA2 hA3
      omega

private lemma quot_unsat_aux {G : SimpleGraph V} (zs : ZoneSystem G) (Inv : QState → Prop)
    (hstep : ∀ q q', Inv q →
      QStep zs.W0.card zs.W1.card zs.W2.card zs.W3.card zs.W4.card zs.W5.card zs.W6.card q q' →
      Inv q')
    (hgoal : ¬ Inv (QGoal zs.W0.card zs.W1.card zs.W2.card zs.W3.card zs.W4.card zs.W5.card zs.W6.card)) :
    ∀ (s : State V) (p : List (Finset V)), Inv (zs.proj s) → Solves G 3 s p → False
  | s, [], hinv, hs => by
      simp only [Solves] at hs
      rw [zs.proj_goal s hs.1 hs.2] at hinv
      exact hgoal hinv
  | s, S :: p, hinv, hs => by
      simp only [Solves] at hs
      exact quot_unsat_aux zs Inv hstep hgoal (s.move S) p
        (hstep (zs.proj s) (zs.proj (s.move S)) hinv (zs.proj_step s S hs.1)) hs.2

/-- **Quotient Invariant Unsolvability Principle:** any `QStep`-closed predicate on `QState`
holding at `QInit` and failing at `QGoal` proves `¬ Solvable G 3`. -/
theorem quot_unsat {G : SimpleGraph V} (zs : ZoneSystem G) (Inv : QState → Prop)
    (hinit : Inv QInit)
    (hstep : ∀ q q', Inv q →
      QStep zs.W0.card zs.W1.card zs.W2.card zs.W3.card zs.W4.card zs.W5.card zs.W6.card q q' →
      Inv q')
    (hgoal : ¬ Inv (QGoal zs.W0.card zs.W1.card zs.W2.card zs.W3.card zs.W4.card zs.W5.card zs.W6.card)) :
    ¬ Solvable G 3 := by
  rintro ⟨p, hp⟩
  have hi : Inv (zs.proj (State.init : State V)) := by rw [zs.proj_init]; exact hinit
  exact quot_unsat_aux zs Inv hstep hgoal State.init p hi hp

/-! ## 2. Closed-Form Invariants for All 10 Minimal Cores -/

/-- The 6 symmetric linear inequalities characterizing the `Inv3` (`∑ r ≤ 3`) invariant regime.
Satisfied by all 8 minimal cores with `max_sats_R = 3` and all their `S₃` permutations. -/
def Inv3Cond (k3 s12 s23 s13 p1 p2 p3 : ℕ) : Prop :=
  7 ≤ k3 + s12 + s23 + s13 + p1 + p2 + p3 ∧
  5 ≤ k3 + s12 + s13 + p1 ∧
  5 ≤ k3 + s12 + s23 + p2 ∧
  5 ≤ k3 + s23 + s13 + p3 ∧
  6 ≤ k3 + s12 + s23 + s13 + p2 + p3 ∧
  6 ≤ k3 + s12 + s23 + s13 + p1 + p3 ∧
  6 ≤ k3 + s12 + s23 + s13 + p1 + p2 ∧
  s23 + p2 + p3 ≤ 2 ∧
  s13 + p1 + p3 ≤ 2 ∧
  s12 + p1 + p2 ≤ 2 ∧
  p1 ≤ 1 ∧ p2 ≤ 1 ∧ p3 ≤ 1 ∧
  3 ≤ k3 + s12 ∧ 3 ≤ k3 + s23 ∧ 3 ≤ k3 + s13 ∧
  4 ≤ k3 + s12 + s13 ∧ 4 ≤ k3 + s12 + s23 ∧ 4 ≤ k3 + s23 + s13

/-- Invariant `Inv3`: at most 3 satellites on `R` (and `R` safe when escort is on `L`). -/
private def Inv3 (q : QState) : Prop :=
  q.r0 + q.r1 + q.r2 + q.r3 + q.r4 + q.r5 + q.r6 ≤ 3 ∧
  (q.escL = true → QSafeR q)

private lemma inv3_unsat {G : SimpleGraph V} (zs : ZoneSystem G)
    (hc : Inv3Cond zs.W0.card zs.W1.card zs.W2.card zs.W3.card zs.W4.card zs.W5.card zs.W6.card) :
    ¬ Solvable G 3 := by
  refine quot_unsat zs Inv3 ?_ ?_ ?_
  · refine ⟨by simp [QInit], fun _ => by simp [QSafeR, QInit]⟩
  · intro q q' hinv hstep
    rcases hinv with ⟨hsum, hsafeR⟩
    cases he : q.escL
    · simp only [QStep, he, Bool.false_eq_true, ↓reduceIte] at hstep
      rcases hstep with ⟨he', hsafeR', hr0, hr1, hr2, hr3, hr4, hr5, hr6⟩
      exact ⟨by omega, fun _ => hsafeR'⟩
    · simp only [QStep, he, ↓reduceIte] at hstep
      rcases hstep with ⟨he', hsafeL', hbd', hm1, hm2, hm3, hr0, hr1, hr2, hr3, hr4, hr5, hr6, hcap⟩
      have hsr := hsafeR he
      refine ⟨?_, by simp [he']⟩
      rcases hsr with ⟨hsr1, hsr2, hsr3⟩
      rcases hsafeL' with ⟨hsl1, hsl2, hsl3⟩
      rcases hbd' with ⟨hb0, hb1, hb2, hb3, hb4, hb5, hb6⟩
      rcases hc with ⟨hc_m, hc_d1, hc_d2, hc_d3, hc_u1, hc_u2, hc_u3,
        hc_r1, hc_r2, hc_r3, hc_p1, hc_p2, hc_p3, hc_k12, hc_k23, hc_k13,
        hc_k1, hc_k2, hc_k3⟩
      cases h1 : q.h1L <;> cases h2 : q.h2L <;> cases h3 : q.h3L <;>
      cases h1' : q'.h1L <;> cases h2' : q'.h2L <;> cases h3' : q'.h3L <;>
      simp only [h1, h2, h3, h1', h2', h3', Bool.false_eq_true, true_implies, false_implies,
        and_self, true_and, false_and, ↓reduceIte] at hsr1 hsr2 hsr3 hsl1 hsl2 hsl3 hm1 hm2 hm3 hcap
      all_goals omega
  · intro hgoal
    have := hgoal.1
    simp only [QGoal] at this
    have := hc.1
    omega

/-- Invariant `Inv4`: at most 4 satellites on `R` (for Core 9 `(0, 3, 3, 3, 0, 0, 0)`). -/
private def Inv4 (q : QState) : Prop :=
  q.r0 + q.r1 + q.r2 + q.r3 + q.r4 + q.r5 + q.r6 ≤ 4 ∧
  (q.escL = true → QSafeR q)

private lemma inv4_core9_unsat {G : SimpleGraph V} (zs : ZoneSystem G)
    (h0 : zs.W0.card = 0) (h1 : zs.W1.card = 3) (h2 : zs.W2.card = 3) (h3 : zs.W3.card = 3)
    (h4 : zs.W4.card = 0) (h5 : zs.W5.card = 0) (h6 : zs.W6.card = 0) :
    ¬ Solvable G 3 := by
  refine quot_unsat zs Inv4 ?_ ?_ ?_
  · refine ⟨by simp [QInit], fun _ => by simp [QSafeR, QInit]⟩
  · intro q q' hinv hstep
    rcases hinv with ⟨hsum, hsafeR⟩
    cases he : q.escL
    · simp only [QStep, he, Bool.false_eq_true, ↓reduceIte] at hstep
      rcases hstep with ⟨he', hsafeR', hr0, hr1, hr2, hr3, hr4, hr5, hr6⟩
      exact ⟨by omega, fun _ => hsafeR'⟩
    · simp only [QStep, he, ↓reduceIte, h0, h1, h2, h3, h4, h5, h6] at hstep
      rcases hstep with ⟨he', hsafeL', hbd', hm1, hm2, hm3, hr0, hr1, hr2, hr3, hr4, hr5, hr6, hcap⟩
      have hsr := hsafeR he
      refine ⟨?_, by simp [he']⟩
      rcases hsr with ⟨hsr1, hsr2, hsr3⟩
      rcases hsafeL' with ⟨hsl1, hsl2, hsl3⟩
      rcases hbd' with ⟨hb0, hb1, hb2, hb3, hb4, hb5, hb6⟩
      cases h1b : q.h1L <;> cases h2b : q.h2L <;> cases h3b : q.h3L <;>
      cases h1b' : q'.h1L <;> cases h2b' : q'.h2L <;> cases h3b' : q'.h3L <;>
      simp only [h1b, h2b, h3b, h1b', h2b', h3b', Bool.false_eq_true, true_implies, false_implies,
        and_self, true_and, false_and, ↓reduceIte] at hsr1 hsr2 hsr3 hsl1 hsl2 hsl3 hm1 hm2 hm3 hcap
      all_goals omega
  · intro hgoal
    have := hgoal.1
    simp only [QGoal, h0, h1, h2, h3, h4, h5, h6] at this
    omega

/-- Invariant `Inv8`: at most 4 satellites on `R` and at most 3 right-bank neighbors per hub
(for Core 8 `(2, 1, 1, 1, 1, 1, 1)`). -/
private def Inv8 (q : QState) : Prop :=
  q.r0 + q.r1 + q.r2 + q.r3 + q.r4 + q.r5 + q.r6 ≤ 4 ∧
  q.r0 + q.r1 + q.r3 + q.r4 ≤ 3 ∧
  q.r0 + q.r1 + q.r2 + q.r5 ≤ 3 ∧
  q.r0 + q.r2 + q.r3 + q.r6 ≤ 3 ∧
  (q.escL = true → QSafeR q)

private lemma inv8_core8_unsat {G : SimpleGraph V} (zs : ZoneSystem G)
    (h0 : zs.W0.card = 2) (h1 : zs.W1.card = 1) (h2 : zs.W2.card = 1) (h3 : zs.W3.card = 1)
    (h4 : zs.W4.card = 1) (h5 : zs.W5.card = 1) (h6 : zs.W6.card = 1) :
    ¬ Solvable G 3 := by
  refine quot_unsat zs Inv8 ?_ ?_ ?_
  · refine ⟨by simp [QInit], by simp [QInit], by simp [QInit], by simp [QInit],
      fun _ => by simp [QSafeR, QInit]⟩
  · intro q q' hinv hstep
    rcases hinv with ⟨hsum, hd1, hd2, hd3, hsafeR⟩
    cases he : q.escL
    · simp only [QStep, he, Bool.false_eq_true, ↓reduceIte] at hstep
      rcases hstep with ⟨he', hsafeR', hr0, hr1, hr2, hr3, hr4, hr5, hr6⟩
      exact ⟨by omega, by omega, by omega, by omega, fun _ => hsafeR'⟩
    · simp only [QStep, he, ↓reduceIte, h0, h1, h2, h3, h4, h5, h6] at hstep
      rcases hstep with ⟨he', hsafeL', hbd', hm1, hm2, hm3, hr0, hr1, hr2, hr3, hr4, hr5, hr6, hcap⟩
      have hsr := hsafeR he
      refine ⟨?_, ?_, ?_, ?_, by simp [he']⟩
      all_goals
        rcases hsr with ⟨hsr1, hsr2, hsr3⟩
        rcases hsafeL' with ⟨hsl1, hsl2, hsl3⟩
        rcases hbd' with ⟨hb0, hb1, hb2, hb3, hb4, hb5, hb6⟩
        cases h1b : q.h1L <;> cases h2b : q.h2L <;> cases h3b : q.h3L <;>
        cases h1b' : q'.h1L <;> cases h2b' : q'.h2L <;> cases h3b' : q'.h3L <;>
        simp only [h1b, h2b, h3b, h1b', h2b', h3b', Bool.false_eq_true, true_implies, false_implies,
          and_self, true_and, false_and, ↓reduceIte] at hsr1 hsr2 hsr3 hsl1 hsl2 hsl3 hm1 hm2 hm3 hcap
        all_goals omega
  · intro hgoal
    have := hgoal.1
    simp only [QGoal, h0, h1, h2, h3, h4, h5, h6] at this
    omega

/-! ## 3. Arithmetic Predicates & `k3 ≥ 4` Reduction to `tier1_soundness` -/

/-- Pure arithmetic pair score in terms of Venn-zone sizes. -/
private def psArith (k3 s_ab s_ac p_a s_bc p_b : ℕ) : ℕ :=
  k3 + s_ab + (if 0 < s_ac + p_a then 1 else 0) + (if 0 < s_bc + p_b then 1 else 0)

/-- Pure arithmetic form of `Tier2Fires`. -/
private def Tier2Arith (k3 s12 s23 s13 p1 p2 p3 : ℕ) : Prop :=
  6 ≤ psArith k3 s12 s13 p1 s23 p2 ∧
  6 ≤ psArith k3 s23 s12 p2 s13 p3 ∧
  6 ≤ psArith k3 s13 s12 p1 s23 p3 ∧
  7 ≤ k3 + s12 + s23 + s13 + p1 + p2 + p3

/-- Pure arithmetic form of `Tier3Fires`. -/
private def Tier3Arith (k3 s12 s23 s13 p1 p2 p3 : ℕ) : Prop :=
  min (psArith k3 s12 s13 p1 s23 p2)
    (min (psArith k3 s23 s12 p2 s13 p3) (psArith k3 s13 s12 p1 s23 p3)) = 5 ∧
  5 ≤ k3 + s12 + s13 + p1 ∧
  5 ≤ k3 + s12 + s23 + p2 ∧
  5 ≤ k3 + s23 + s13 + p3 ∧
  (if s12 = 0 then 1 else 0) + (if s23 = 0 then 1 else 0) + (if s13 = 0 then 1 else 0) ≤ 1

private lemma psArith_le_add_two (k3 s a b c d : ℕ) :
    psArith k3 s a b c d ≤ k3 + s + 2 := by
  unfold psArith; split_ifs <;> omega

private lemma psArith_le_sum (k3 s a b c d : ℕ) :
    psArith k3 s a b c d ≤ k3 + s + a + b + c + d := by
  unfold psArith; split_ifs <;> omega

private lemma psArith_le_left (k3 s a b c d : ℕ) :
    psArith k3 s a b c d ≤ k3 + s + a + b + 1 := by
  unfold psArith; split_ifs <;> omega

private lemma psArith_le_right (k3 s a b c d : ℕ) :
    psArith k3 s a b c d ≤ k3 + s + c + d + 1 := by
  unfold psArith; split_ifs <;> omega

private lemma tier3Arith_k3_le3 {k3 s12 s23 s13 p1 p2 p3 : ℕ}
    (ht3 : Tier3Arith k3 s12 s23 s13 p1 p2 p3) : k3 ≤ 3 := by
  rcases ht3 with ⟨hmin, _, _, _, hsz⟩
  simp only [psArith] at hmin
  split_ifs at hmin hsz <;> omega

omit [Fintype V] in
/-- Constructive size-2 matching between 3 hubs and their private neighborhood sets. -/
private lemma exists_matching_2 (N1 N2 N3 : Finset V)
    (h12 : (N1 ∪ N2).Nonempty) (h23 : (N2 ∪ N3).Nonempty) (h13 : (N1 ∪ N3).Nonempty)
    (hall : 2 ≤ (N1 ∪ N2 ∪ N3).card) :
    (∃ x ∈ N1, ∃ y ∈ N2, x ≠ y) ∨
    (∃ x ∈ N2, ∃ y ∈ N3, x ≠ y) ∨
    (∃ x ∈ N1, ∃ y ∈ N3, x ≠ y) := by
  obtain ⟨x, hx⟩ := h23
  rcases mem_union.mp hx with hx2 | hx3
  · by_cases hne : ((N1 ∪ N3) \ {x}).Nonempty
    · obtain ⟨y, hy⟩ := hne
      rw [mem_sdiff, mem_singleton, mem_union] at hy
      rcases hy.1 with hy1 | hy3
      · exact Or.inl ⟨y, hy1, x, hx2, hy.2⟩
      · exact Or.inr (Or.inl ⟨x, hx2, y, hy3, Ne.symm hy.2⟩)
    · rw [Finset.not_nonempty_iff_eq_empty, Finset.sdiff_eq_empty_iff_subset] at hne
      obtain ⟨z, hz⟩ := h13
      have hzx : z = x := mem_singleton.mp (hne hz)
      subst hzx
      have hsub : N1 ∪ N2 ∪ N3 ⊆ N2 := by
        intro u hu
        rcases mem_union.mp hu with h12u | h3u
        · rcases mem_union.mp h12u with h1u | h2u
          · have : u = z := mem_singleton.mp (hne (mem_union_left _ h1u)); exact this ▸ hx2
          · exact h2u
        · have : u = z := mem_singleton.mp (hne (mem_union_right _ h3u)); exact this ▸ hx2
      have hN2 : 2 ≤ N2.card := hall.trans (Finset.card_le_card hsub)
      have hN2_sdiff : (N2 \ {z}).Nonempty := by
        rw [← Finset.card_pos, Finset.card_sdiff_of_subset (Finset.singleton_subset_iff.mpr hx2)]
        simp; omega
      obtain ⟨y, hy⟩ := hN2_sdiff
      rw [mem_sdiff, mem_singleton] at hy
      rcases mem_union.mp hz with hz1 | hz3
      · exact Or.inl ⟨z, hz1, y, hy.1, Ne.symm hy.2⟩
      · exact Or.inr (Or.inl ⟨y, hy.1, z, hz3, hy.2⟩)
  · by_cases hne : ((N1 ∪ N2) \ {x}).Nonempty
    · obtain ⟨y, hy⟩ := hne
      rw [mem_sdiff, mem_singleton, mem_union] at hy
      rcases hy.1 with hy1 | hy2
      · exact Or.inr (Or.inr ⟨y, hy1, x, hx3, hy.2⟩)
      · exact Or.inr (Or.inl ⟨y, hy2, x, hx3, hy.2⟩)
    · rw [Finset.not_nonempty_iff_eq_empty, Finset.sdiff_eq_empty_iff_subset] at hne
      obtain ⟨z, hz⟩ := h12
      have hzx : z = x := mem_singleton.mp (hne hz)
      subst hzx
      have hsub : N1 ∪ N2 ∪ N3 ⊆ N3 := by
        intro u hu
        rcases mem_union.mp hu with h12u | h3u
        · have : u = z := mem_singleton.mp (hne h12u); exact this ▸ hx3
        · exact h3u
      have hN3 : 2 ≤ N3.card := hall.trans (Finset.card_le_card hsub)
      have hN3_sdiff : (N3 \ {z}).Nonempty := by
        rw [← Finset.card_pos, Finset.card_sdiff_of_subset (Finset.singleton_subset_iff.mpr hx3)]
        simp; omega
      obtain ⟨y, hy⟩ := hN3_sdiff
      rw [mem_sdiff, mem_singleton] at hy
      rcases mem_union.mp hz with hz1 | hz2
      · exact Or.inr (Or.inr ⟨z, hz1, y, hy.1, Ne.symm hy.2⟩)
      · exact Or.inr (Or.inl ⟨z, hz2, y, hy.1, Ne.symm hy.2⟩)

omit [Fintype V] in
/-- Helper: Hall's marriage theorem for 2 sets. -/
private lemma exists_matching_pair (A B : Finset V)
    (hA : A.Nonempty) (hB : B.Nonempty) (hAB : 2 ≤ (A ∪ B).card) :
    ∃ x ∈ A, ∃ y ∈ B, x ≠ y := by
  obtain ⟨x, hx⟩ := hA
  by_cases hne : (B \ {x}).Nonempty
  · obtain ⟨y, hy⟩ := hne
    rw [mem_sdiff, mem_singleton] at hy
    exact ⟨x, hx, y, hy.1, Ne.symm hy.2⟩
  · rw [Finset.not_nonempty_iff_eq_empty, Finset.sdiff_eq_empty_iff_subset] at hne
    obtain ⟨b, hb⟩ := hB
    have hbx : b = x := mem_singleton.mp (hne hb)
    subst hbx
    have hsub : A ∪ B ⊆ A := Finset.union_subset (subset_refl _) (fun u hu =>
      by rw [mem_singleton.mp (hne hu)]; exact hx)
    have hA2 : 2 ≤ A.card := hAB.trans (Finset.card_le_card hsub)
    have hAs : (A \ {b}).Nonempty := by
      rw [← Finset.card_pos, Finset.card_sdiff_of_subset (Finset.singleton_subset_iff.mpr hx)]
      simp; omega
    obtain ⟨y, hy⟩ := hAs
    rw [mem_sdiff, mem_singleton] at hy
    exact ⟨y, hy.1, b, hb, hy.2⟩

omit [Fintype V] in
/-- Constructive Hall's marriage theorem for 3 sets. -/
private lemma exists_matching_3 (N1 N2 N3 : Finset V)
    (h1 : N1.Nonempty) (h2 : N2.Nonempty) (h3 : N3.Nonempty)
    (h12 : 2 ≤ (N1 ∪ N2).card) (h23 : 2 ≤ (N2 ∪ N3).card) (h13 : 2 ≤ (N1 ∪ N3).card)
    (hall : 3 ≤ (N1 ∪ N2 ∪ N3).card) :
    ∃ x1 ∈ N1, ∃ x2 ∈ N2, ∃ x3 ∈ N3, x1 ≠ x2 ∧ x1 ≠ x3 ∧ x2 ≠ x3 := by
  -- Helper: picking x1 ∈ N1 succeeds whenever N2\{x1}, N3\{x1} satisfy 2-set Hall
  have try_x1 : ∀ x1 ∈ N1,
      (N2 \ {x1}).Nonempty → (N3 \ {x1}).Nonempty → 2 ≤ ((N2 \ {x1}) ∪ (N3 \ {x1})).card →
      ∃ x1 ∈ N1, ∃ x2 ∈ N2, ∃ x3 ∈ N3, x1 ≠ x2 ∧ x1 ≠ x3 ∧ x2 ≠ x3 := by
    intro x1 hx1 h2' h3' h23'
    obtain ⟨x2, hx2, x3, hx3, hne23⟩ := exists_matching_pair _ _ h2' h3' h23'
    rw [mem_sdiff, mem_singleton] at hx2 hx3
    exact ⟨x1, hx1, x2, hx2.1, x3, hx3.1, Ne.symm hx2.2, Ne.symm hx3.2, hne23⟩
  have hcard_sdiff : ∀ (S : Finset V) (x : V), S.card - 1 ≤ (S \ {x}).card := by
    intro S x
    by_cases hx : x ∈ S
    · rw [Finset.card_sdiff_of_subset (Finset.singleton_subset_iff.mpr hx)]; simp
    · rw [Finset.sdiff_singleton_eq_erase, Finset.erase_eq_of_notMem hx]; omega
  by_cases h23_eq : (N2 ∪ N3).card = 2
  · -- Pick x1 ∈ N1 \ (N2 ∪ N3)
    have hdiff : (N1 \ (N2 ∪ N3)).Nonempty := by
      rw [← Finset.card_pos]
      have hsub : N1 ∪ N2 ∪ N3 ⊆ (N1 \ (N2 ∪ N3)) ∪ (N2 ∪ N3) := by
        intro u hu
        by_cases hm : u ∈ N2 ∪ N3
        · exact mem_union_right _ hm
        · refine mem_union_left _ (mem_sdiff.mpr ⟨?_, hm⟩)
          simp only [mem_union] at hu hm
          tauto
      have := (hall.trans (Finset.card_le_card hsub)).trans (Finset.card_union_le _ _)
      omega
    obtain ⟨x1, hx1⟩ := hdiff
    rw [mem_sdiff, mem_union, not_or] at hx1
    have hN2s : N2 \ {x1} = N2 := by
      rw [Finset.sdiff_singleton_eq_erase, Finset.erase_eq_of_notMem hx1.2.1]
    have hN3s : N3 \ {x1} = N3 := by
      rw [Finset.sdiff_singleton_eq_erase, Finset.erase_eq_of_notMem hx1.2.2]
    exact try_x1 x1 hx1.1 (by rw [hN2s]; exact h2) (by rw [hN3s]; exact h3)
      (by rw [hN2s, hN3s]; exact h23)
  · have h23_ge3 : 3 ≤ (N2 ∪ N3).card := by omega
    by_cases h2_ge2 : 2 ≤ N2.card
    · by_cases h3_ge2 : 2 ≤ N3.card
      · obtain ⟨x1, hx1⟩ := h1
        have h2' : (N2 \ {x1}).Nonempty := by
          rw [← Finset.card_pos]; have := hcard_sdiff N2 x1; omega
        have h3' : (N3 \ {x1}).Nonempty := by
          rw [← Finset.card_pos]; have := hcard_sdiff N3 x1; omega
        have h23' : 2 ≤ ((N2 \ {x1}) ∪ (N3 \ {x1})).card := by
          rw [← Finset.union_sdiff_distrib]; have := hcard_sdiff (N2 ∪ N3) x1; omega
        exact try_x1 x1 hx1 h2' h3' h23'
      · -- |N3| = 1, |N2| ≥ 2
        have hN3_1 : N3.card = 1 := by have := Finset.card_pos.mpr h3; omega
        obtain ⟨u, hu⟩ := Finset.card_eq_one.mp hN3_1
        have hdiff : (N1 \ {u}).Nonempty := by
          rw [← Finset.card_pos]
          have hsub : N1 ∪ N3 ⊆ (N1 \ {u}) ∪ {u} := by
            intro x hx
            by_cases hxu : x = u
            · exact mem_union_right _ (mem_singleton.mpr hxu)
            · refine mem_union_left _ (mem_sdiff.mpr ⟨?_, mem_singleton.not.mpr hxu⟩)
              rcases mem_union.mp hx with h | h
              · exact h
              · rw [hu, mem_singleton] at h; exact absurd h hxu
          have := (h13.trans (Finset.card_le_card hsub)).trans (Finset.card_union_le _ _)
          rw [Finset.card_singleton] at this; omega
        obtain ⟨x1, hx1⟩ := hdiff
        rw [mem_sdiff, mem_singleton] at hx1
        have h2' : (N2 \ {x1}).Nonempty := by
          rw [← Finset.card_pos]; have := hcard_sdiff N2 x1; omega
        have h3' : (N3 \ {x1}).Nonempty :=
          ⟨u, mem_sdiff.mpr ⟨by rw [hu]; exact mem_singleton_self u, mem_singleton.not.mpr (Ne.symm hx1.2)⟩⟩
        have h23' : 2 ≤ ((N2 \ {x1}) ∪ (N3 \ {x1})).card := by
          rw [← Finset.union_sdiff_distrib]; have := hcard_sdiff (N2 ∪ N3) x1; omega
        exact try_x1 x1 hx1.1 h2' h3' h23'
    · -- |N2| = 1 (hence |N3| ≥ 2 because |N2 ∪ N3| ≥ 3)
      have hN2_1 : N2.card = 1 := by have := Finset.card_pos.mpr h2; omega
      have h3_ge2 : 2 ≤ N3.card := by
        have := Finset.card_union_le N2 N3; omega
      obtain ⟨u, hu⟩ := Finset.card_eq_one.mp hN2_1
      have hdiff : (N1 \ {u}).Nonempty := by
        rw [← Finset.card_pos]
        have hsub : N1 ∪ N2 ⊆ (N1 \ {u}) ∪ {u} := by
          intro x hx
          by_cases hxu : x = u
          · exact mem_union_right _ (mem_singleton.mpr hxu)
          · refine mem_union_left _ (mem_sdiff.mpr ⟨?_, mem_singleton.not.mpr hxu⟩)
            rcases mem_union.mp hx with h | h
            · exact h
            · rw [hu, mem_singleton] at h; exact absurd h hxu
        have := (h12.trans (Finset.card_le_card hsub)).trans (Finset.card_union_le _ _)
        rw [Finset.card_singleton] at this; omega
      obtain ⟨x1, hx1⟩ := hdiff
      rw [mem_sdiff, mem_singleton] at hx1
      have h2' : (N2 \ {x1}).Nonempty :=
        ⟨u, mem_sdiff.mpr ⟨by rw [hu]; exact mem_singleton_self u, mem_singleton.not.mpr (Ne.symm hx1.2)⟩⟩
      have h3' : (N3 \ {x1}).Nonempty := by
        rw [← Finset.card_pos]; have := hcard_sdiff N3 x1; omega
      have h23' : 2 ≤ ((N2 \ {x1}) ∪ (N3 \ {x1})).card := by
        rw [← Finset.union_sdiff_distrib]; have := hcard_sdiff (N2 ∪ N3) x1; omega
      exact try_x1 x1 hx1.1 h2' h3' h23'

/-- For `k3 ≥ 4`, `Tier2Arith` implies `¬ Solvable G 3` by constructing a private matching `M`
with `k3 + M.card ≥ 7` and applying `tier1_soundness`. -/
private lemma k3_ge4_tier2_unsat {G : SimpleGraph V} (zs : ZoneSystem G)
    (hk4 : 4 ≤ zs.W0.card)
    (ht2 : Tier2Arith zs.W0.card zs.W1.card zs.W2.card zs.W3.card zs.W4.card zs.W5.card zs.W6.card) :
    ¬ Solvable G 3 := by
  let C3 : Finset V := {zs.h1, zs.h2, zs.h3}
  have hC3_card : C3.card = 3 := by
    simp [C3, zs.h12, zs.h13, zs.h23]
  let S_priv : Finset V := zs.W1 ∪ zs.W2 ∪ zs.W3 ∪ zs.W4 ∪ zs.W5 ∪ zs.W6
  have h_sh_adj : ∀ c ∈ C3, ∀ x ∈ zs.W0, G.Adj c x := by
    intro c hc x hx
    simp only [C3, mem_insert, mem_singleton] at hc
    rcases hc with rfl | rfl | rfl
    · exact (zs.adj0 x hx).1
    · exact (zs.adj0 x hx).2.1
    · exact (zs.adj0 x hx).2.2
  have h_sh_disj_C : Disjoint zs.W0 C3 := by
    rw [Finset.disjoint_right]
    intro c hc hx
    simp only [C3, mem_insert, mem_singleton] at hc
    rcases hc with rfl | rfl | rfl
    · exact zs.h1_not.1 hx
    · exact zs.h2_not.1 hx
    · exact zs.h3_not.1 hx
  have h_pr_disj_C : Disjoint S_priv C3 := by
    rw [Finset.disjoint_right]
    intro c hc hx
    simp only [C3, mem_insert, mem_singleton] at hc
    simp only [S_priv, mem_union] at hx
    rcases hc with rfl | rfl | rfl
    · rcases hx with (((((h | h) | h) | h) | h) | h)
      · exact zs.h1_not.2.1 h
      · exact zs.h1_not.2.2.1 h
      · exact zs.h1_not.2.2.2.1 h
      · exact zs.h1_not.2.2.2.2.1 h
      · exact zs.h1_not.2.2.2.2.2.1 h
      · exact zs.h1_not.2.2.2.2.2.2 h
    · rcases hx with (((((h | h) | h) | h) | h) | h)
      · exact zs.h2_not.2.1 h
      · exact zs.h2_not.2.2.1 h
      · exact zs.h2_not.2.2.2.1 h
      · exact zs.h2_not.2.2.2.2.1 h
      · exact zs.h2_not.2.2.2.2.2.1 h
      · exact zs.h2_not.2.2.2.2.2.2 h
    · rcases hx with (((((h | h) | h) | h) | h) | h)
      · exact zs.h3_not.2.1 h
      · exact zs.h3_not.2.2.1 h
      · exact zs.h3_not.2.2.2.1 h
      · exact zs.h3_not.2.2.2.2.1 h
      · exact zs.h3_not.2.2.2.2.2.1 h
      · exact zs.h3_not.2.2.2.2.2.2 h
  have h_sh_pr_disj : Disjoint zs.W0 S_priv := by
    simp only [S_priv, Finset.disjoint_union_right]
    exact ⟨⟨⟨⟨⟨zs.disj01, zs.disj02⟩, zs.disj03⟩, zs.disj04⟩, zs.disj05⟩, zs.disj06⟩
  -- Private neighborhoods of h1, h2, h3 inside S_priv
  let N1 : Finset V := zs.W1 ∪ zs.W3 ∪ zs.W4
  let N2 : Finset V := zs.W1 ∪ zs.W2 ∪ zs.W5
  let N3 : Finset V := zs.W2 ∪ zs.W3 ∪ zs.W6
  have hN1_adj : ∀ x ∈ N1, x ∈ S_priv ∧ G.Adj zs.h1 x := by
    intro x hx; simp only [N1, mem_union] at hx
    rcases hx with (h | h) | h
    · exact ⟨by simp [S_priv, h], (zs.adj1 x h).1⟩
    · exact ⟨by simp [S_priv, h], (zs.adj3 x h).1⟩
    · exact ⟨by simp [S_priv, h], zs.adj4 x h⟩
  have hN2_adj : ∀ x ∈ N2, x ∈ S_priv ∧ G.Adj zs.h2 x := by
    intro x hx; simp only [N2, mem_union] at hx
    rcases hx with (h | h) | h
    · exact ⟨by simp [S_priv, h], (zs.adj1 x h).2⟩
    · exact ⟨by simp [S_priv, h], (zs.adj2 x h).1⟩
    · exact ⟨by simp [S_priv, h], zs.adj5 x h⟩
  have hN3_adj : ∀ x ∈ N3, x ∈ S_priv ∧ G.Adj zs.h3 x := by
    intro x hx; simp only [N3, mem_union] at hx
    rcases hx with (h | h) | h
    · exact ⟨by simp [S_priv, h], (zs.adj2 x h).2⟩
    · exact ⟨by simp [S_priv, h], (zs.adj3 x h).2⟩
    · exact ⟨by simp [S_priv, h], zs.adj6 x h⟩
  -- Exact cardinalities of N1, N2, N3 and their unions
  have hN1_card : N1.card = zs.W1.card + zs.W3.card + zs.W4.card := by
    simp only [N1]
    rw [Finset.card_union_of_disjoint (Finset.disjoint_union_left.mpr ⟨zs.disj14, zs.disj34⟩),
        Finset.card_union_of_disjoint zs.disj13]
  have hN2_card : N2.card = zs.W1.card + zs.W2.card + zs.W5.card := by
    simp only [N2]
    rw [Finset.card_union_of_disjoint (Finset.disjoint_union_left.mpr ⟨zs.disj15, zs.disj25⟩),
        Finset.card_union_of_disjoint zs.disj12]
  have hN3_card : N3.card = zs.W2.card + zs.W3.card + zs.W6.card := by
    simp only [N3]
    rw [Finset.card_union_of_disjoint (Finset.disjoint_union_left.mpr ⟨zs.disj26, zs.disj36⟩),
        Finset.card_union_of_disjoint zs.disj23]
  have hN12_eq : N1 ∪ N2 = zs.W1 ∪ zs.W2 ∪ zs.W3 ∪ zs.W4 ∪ zs.W5 := by
    ext x; simp only [N1, N2, mem_union]; tauto
  have hN23_eq : N2 ∪ N3 = zs.W1 ∪ zs.W2 ∪ zs.W3 ∪ zs.W5 ∪ zs.W6 := by
    ext x; simp only [N2, N3, mem_union]; tauto
  have hN13_eq : N1 ∪ N3 = zs.W1 ∪ zs.W2 ∪ zs.W3 ∪ zs.W4 ∪ zs.W6 := by
    ext x; simp only [N1, N3, mem_union]; tauto
  have hN123_eq : N1 ∪ N2 ∪ N3 = S_priv := by
    ext x; simp only [N1, N2, N3, S_priv, mem_union]; tauto
  have hN12_card : (N1 ∪ N2).card = zs.W1.card + zs.W2.card + zs.W3.card + zs.W4.card + zs.W5.card := by
    rw [hN12_eq]
    rw [Finset.card_union_of_disjoint (by simp [zs.disj15, zs.disj25, zs.disj35, zs.disj45]),
        Finset.card_union_of_disjoint (by simp [zs.disj14, zs.disj24, zs.disj34]),
        Finset.card_union_of_disjoint (by simp [zs.disj13, zs.disj23]),
        Finset.card_union_of_disjoint zs.disj12]
  have hN23_card : (N2 ∪ N3).card = zs.W1.card + zs.W2.card + zs.W3.card + zs.W5.card + zs.W6.card := by
    rw [hN23_eq]
    rw [Finset.card_union_of_disjoint (by simp [zs.disj16, zs.disj26, zs.disj36, zs.disj56]),
        Finset.card_union_of_disjoint (by simp [zs.disj15, zs.disj25, zs.disj35]),
        Finset.card_union_of_disjoint (by simp [zs.disj13, zs.disj23]),
        Finset.card_union_of_disjoint zs.disj12]
  have hN13_card : (N1 ∪ N3).card = zs.W1.card + zs.W2.card + zs.W3.card + zs.W4.card + zs.W6.card := by
    rw [hN13_eq]
    rw [Finset.card_union_of_disjoint (by simp [zs.disj16, zs.disj26, zs.disj36, zs.disj46]),
        Finset.card_union_of_disjoint (by simp [zs.disj14, zs.disj24, zs.disj34]),
        Finset.card_union_of_disjoint (by simp [zs.disj13, zs.disj23]),
        Finset.card_union_of_disjoint zs.disj12]
  have hSpriv_card : S_priv.card = zs.W1.card + zs.W2.card + zs.W3.card + zs.W4.card + zs.W5.card + zs.W6.card := by
    simp only [S_priv]
    rw [Finset.card_union_of_disjoint (by simp [zs.disj16, zs.disj26, zs.disj36, zs.disj46, zs.disj56]),
        Finset.card_union_of_disjoint (by simp [zs.disj15, zs.disj25, zs.disj35, zs.disj45]),
        Finset.card_union_of_disjoint (by simp [zs.disj14, zs.disj24, zs.disj34]),
        Finset.card_union_of_disjoint (by simp [zs.disj13, zs.disj23]),
        Finset.card_union_of_disjoint zs.disj12]
  -- Finish via tier1_soundness once we exhibit M with 7 ≤ k3 + M.card
  have finish : ∀ M : Finset (V × V), IsPrivateMatching G C3 S_priv M → 7 ≤ zs.W0.card + M.card →
      ¬ Solvable G 3 := by
    intro M hM hscore
    have h := tier1_soundness G C3 zs.W0 S_priv M h_sh_adj h_sh_disj_C h_pr_disj_C h_sh_pr_disj hM
      (by rw [hC3_card]; omega)
    rwa [hC3_card] at h
  rcases ht2 with ⟨hps12, hps23, hps13, hm⟩
  have hps12_sum := psArith_le_sum zs.W0.card zs.W1.card zs.W3.card zs.W4.card zs.W2.card zs.W5.card
  have hps23_sum := psArith_le_sum zs.W0.card zs.W2.card zs.W1.card zs.W5.card zs.W3.card zs.W6.card
  have hps13_sum := psArith_le_sum zs.W0.card zs.W3.card zs.W1.card zs.W4.card zs.W2.card zs.W6.card
  have hps12_l := psArith_le_left zs.W0.card zs.W1.card zs.W3.card zs.W4.card zs.W2.card zs.W5.card
  have hps12_r := psArith_le_right zs.W0.card zs.W1.card zs.W3.card zs.W4.card zs.W2.card zs.W5.card
  have hps23_r := psArith_le_right zs.W0.card zs.W2.card zs.W1.card zs.W5.card zs.W3.card zs.W6.card
  by_cases hk7 : 7 ≤ zs.W0.card
  · exact finish ∅ ⟨by simp, by simp⟩ (by simp; omega)
  · by_cases hk6 : zs.W0.card = 6
    · have hne : (N1 ∪ N2 ∪ N3).Nonempty := by
        rw [hN123_eq, ← Finset.card_pos]; omega
      obtain ⟨x, hx⟩ := hne
      simp only [mem_union] at hx
      rcases hx with (hx1 | hx2) | hx3
      · refine finish {(zs.h1, x)} ⟨?_, ?_⟩ (by simp; omega)
        · intro e he; rw [mem_singleton.mp he]; exact ⟨by simp [C3], hN1_adj x hx1⟩
        · intro e1 h1 e2 h2 hne; rw [mem_singleton.mp h1, mem_singleton.mp h2] at hne; exact absurd rfl hne
      · refine finish {(zs.h2, x)} ⟨?_, ?_⟩ (by simp; omega)
        · intro e he; rw [mem_singleton.mp he]; exact ⟨by simp [C3], hN2_adj x hx2⟩
        · intro e1 h1 e2 h2 hne; rw [mem_singleton.mp h1, mem_singleton.mp h2] at hne; exact absurd rfl hne
      · refine finish {(zs.h3, x)} ⟨?_, ?_⟩ (by simp; omega)
        · intro e he; rw [mem_singleton.mp he]; exact ⟨by simp [C3], hN3_adj x hx3⟩
        · intro e1 h1 e2 h2 hne; rw [mem_singleton.mp h1, mem_singleton.mp h2] at hne; exact absurd rfl hne
    · by_cases hk5 : zs.W0.card = 5
      · have h12ne : (N1 ∪ N2).Nonempty := by rw [← Finset.card_pos]; omega
        have h23ne : (N2 ∪ N3).Nonempty := by rw [← Finset.card_pos]; omega
        have h13ne : (N1 ∪ N3).Nonempty := by rw [← Finset.card_pos]; omega
        have hall2 : 2 ≤ (N1 ∪ N2 ∪ N3).card := by rw [hN123_eq]; omega
        rcases exists_matching_2 N1 N2 N3 h12ne h23ne h13ne hall2 with
          ⟨x, hx, y, hy, hxy⟩ | ⟨x, hx, y, hy, hxy⟩ | ⟨x, hx, y, hy, hxy⟩
        · refine finish {(zs.h1, x), (zs.h2, y)} ⟨?_, ?_⟩ ?_
          · intro e he; simp only [mem_insert, mem_singleton] at he
            rcases he with rfl | rfl
            · exact ⟨by simp [C3], hN1_adj x hx⟩
            · exact ⟨by simp [C3], hN2_adj y hy⟩
          · intro e1 h1 e2 h2 hne
            simp only [mem_insert, mem_singleton] at h1 h2
            rcases h1 with rfl | rfl <;> rcases h2 with rfl | rfl
            · exact absurd rfl hne
            · exact ⟨zs.h12, hxy⟩
            · exact ⟨zs.h12.symm, hxy.symm⟩
            · exact absurd rfl hne
          · have hpair : (zs.h1, x) ≠ (zs.h2, y) := fun h => zs.h12 (congrArg Prod.fst h)
            rw [Finset.card_pair hpair]; omega
        · refine finish {(zs.h2, x), (zs.h3, y)} ⟨?_, ?_⟩ ?_
          · intro e he; simp only [mem_insert, mem_singleton] at he
            rcases he with rfl | rfl
            · exact ⟨by simp [C3], hN2_adj x hx⟩
            · exact ⟨by simp [C3], hN3_adj y hy⟩
          · intro e1 h1 e2 h2 hne
            simp only [mem_insert, mem_singleton] at h1 h2
            rcases h1 with rfl | rfl <;> rcases h2 with rfl | rfl
            · exact absurd rfl hne
            · exact ⟨zs.h23, hxy⟩
            · exact ⟨zs.h23.symm, hxy.symm⟩
            · exact absurd rfl hne
          · have hpair : (zs.h2, x) ≠ (zs.h3, y) := fun h => zs.h23 (congrArg Prod.fst h)
            rw [Finset.card_pair hpair]; omega
        · refine finish {(zs.h1, x), (zs.h3, y)} ⟨?_, ?_⟩ ?_
          · intro e he; simp only [mem_insert, mem_singleton] at he
            rcases he with rfl | rfl
            · exact ⟨by simp [C3], hN1_adj x hx⟩
            · exact ⟨by simp [C3], hN3_adj y hy⟩
          · intro e1 h1 e2 h2 hne
            simp only [mem_insert, mem_singleton] at h1 h2
            rcases h1 with rfl | rfl <;> rcases h2 with rfl | rfl
            · exact absurd rfl hne
            · exact ⟨zs.h13, hxy⟩
            · exact ⟨zs.h13.symm, hxy.symm⟩
            · exact absurd rfl hne
          · have hpair : (zs.h1, x) ≠ (zs.h3, y) := fun h => zs.h13 (congrArg Prod.fst h)
            rw [Finset.card_pair hpair]; omega
      · -- k3 = 4: Hall's 3-set matching
        have hk4eq : zs.W0.card = 4 := by omega
        have h1ne : N1.Nonempty := by rw [← Finset.card_pos]; omega
        have h2ne : N2.Nonempty := by rw [← Finset.card_pos]; omega
        have h3ne : N3.Nonempty := by rw [← Finset.card_pos]; omega
        have h12ge : 2 ≤ (N1 ∪ N2).card := by omega
        have h23ge : 2 ≤ (N2 ∪ N3).card := by omega
        have h13ge : 2 ≤ (N1 ∪ N3).card := by omega
        have hall3 : 3 ≤ (N1 ∪ N2 ∪ N3).card := by rw [hN123_eq]; omega
        obtain ⟨x1, hx1, x2, hx2, x3, hx3, hne12, hne13, hne23⟩ :=
          exists_matching_3 N1 N2 N3 h1ne h2ne h3ne h12ge h23ge h13ge hall3
        refine finish {(zs.h1, x1), (zs.h2, x2), (zs.h3, x3)} ⟨?_, ?_⟩ ?_
        · intro e he; simp only [mem_insert, mem_singleton] at he
          rcases he with rfl | rfl | rfl
          · exact ⟨by simp [C3], hN1_adj x1 hx1⟩
          · exact ⟨by simp [C3], hN2_adj x2 hx2⟩
          · exact ⟨by simp [C3], hN3_adj x3 hx3⟩
        · intro e1 h1 e2 h2 hne
          simp only [mem_insert, mem_singleton] at h1 h2
          rcases h1 with rfl | rfl | rfl <;> rcases h2 with rfl | rfl | rfl
          · exact absurd rfl hne
          · exact ⟨zs.h12, hne12⟩
          · exact ⟨zs.h13, hne13⟩
          · exact ⟨zs.h12.symm, hne12.symm⟩
          · exact absurd rfl hne
          · exact ⟨zs.h23, hne23⟩
          · exact ⟨zs.h13.symm, hne13.symm⟩
          · exact ⟨zs.h23.symm, hne23.symm⟩
          · exact absurd rfl hne
        · have hp12 : (zs.h1, x1) ≠ (zs.h2, x2) := fun h => zs.h12 (congrArg Prod.fst h)
          have hp13 : (zs.h1, x1) ≠ (zs.h3, x3) := fun h => zs.h13 (congrArg Prod.fst h)
          have hp23 : (zs.h2, x2) ≠ (zs.h3, x3) := fun h => zs.h23 (congrArg Prod.fst h)
          have hcard3 : ({(zs.h1, x1), (zs.h2, x2), (zs.h3, x3)} : Finset (V × V)).card = 3 := by
            simp [hp12, hp13, hp23]
          omega

/-! ## 4. Pure Arithmetic Classification (`k3 ≤ 3`) & Main Soundness Theorems -/

/-- A 7-vector is covered if it dominates Core 9 `(0,3,3,3,0,0,0)`, Core 8 `(2,1,1,1,1,1,1)`,
or some vector satisfying `Inv3Cond`. -/
private def Covered (k3 s12 s23 s13 p1 p2 p3 : ℕ) : Prop :=
  (3 ≤ s12 ∧ 3 ≤ s23 ∧ 3 ≤ s13) ∨
  (2 ≤ k3 ∧ 1 ≤ s12 ∧ 1 ≤ s23 ∧ 1 ≤ s13 ∧ 1 ≤ p1 ∧ 1 ≤ p2 ∧ 1 ≤ p3) ∨
  ∃ v0 v1 v2 v3 v4 v5 v6,
    v0 ≤ k3 ∧ v1 ≤ s12 ∧ v2 ≤ s23 ∧ v3 ≤ s13 ∧ v4 ≤ p1 ∧ v5 ≤ p2 ∧ v6 ≤ p3 ∧
    Inv3Cond v0 v1 v2 v3 v4 v5 v6

/-- Ordered case (`s12 ≤ s23 ≤ s13`) of the `k3 ≤ 3` dominance theorem. -/
private lemma covered_of_ordered {k3 s12 s23 s13 p1 p2 p3 : ℕ}
    (hk3 : k3 ≤ 3) (hord1 : s12 ≤ s23) (hord2 : s23 ≤ s13)
    (ht : Tier2Arith k3 s12 s23 s13 p1 p2 p3 ∨ Tier3Arith k3 s12 s23 s13 p1 p2 p3) :
    Covered k3 s12 s23 s13 p1 p2 p3 := by
  have hps12 : 5 ≤ psArith k3 s12 s13 p1 s23 p2 := by
    rcases ht with ⟨h, _, _, _⟩ | ⟨hmin, _, _, _, _⟩ <;> omega
  have hps12_ub := psArith_le_add_two k3 s12 s13 p1 s23 p2
  have hk_cases : k3 = 0 ∨ k3 = 1 ∨ k3 = 2 ∨ k3 = 3 := by omega
  rcases hk_cases with rfl | rfl | rfl | rfl
  · -- k3 = 0: dominates Core 9 (0, 3, 3, 3, 0, 0, 0)
    exact Or.inl ⟨by omega, by omega, by omega⟩
  · -- k3 = 1: dominates Core 0 (1, 2, 2, 2, 0, 0, 0)
    refine Or.inr (Or.inr ⟨1, 2, 2, 2, 0, 0, 0, by omega, by omega, by omega, by omega,
      by omega, by omega, by omega, by unfold Inv3Cond; omega⟩)
  · -- k3 = 2
    have hs12 : 1 ≤ s12 := by omega
    by_cases hs23 : 2 ≤ s23
    · -- Core 2: (2, 1, 2, 2, 0, 0, 0)
      refine Or.inr (Or.inr ⟨2, 1, 2, 2, 0, 0, 0, by omega, by omega, by omega, by omega,
        by omega, by omega, by omega, by unfold Inv3Cond; omega⟩)
    · -- s12 = 1, s23 = 1 ⇒ ps12 ≤ 5 ⇒ must be Tier 3
      have ht3 : Tier3Arith 2 s12 s23 s13 p1 p2 p3 := by
        rcases ht with ⟨h12, _, _, _⟩ | h3
        · omega
        · exact h3
      rcases ht3 with ⟨_, hd1, hd2, hd3, _⟩
      by_cases hs13 : 2 ≤ s13
      · -- Core 1: (2, 1, 1, 2, 0, 1, 0)
        refine Or.inr (Or.inr ⟨2, 1, 1, 2, 0, 1, 0, by omega, by omega, by omega, by omega,
          by omega, by omega, by omega, by unfold Inv3Cond; omega⟩)
      · -- Core 8: (2, 1, 1, 1, 1, 1, 1)
        exact Or.inr (Or.inl ⟨by omega, by omega, by omega, by omega, by omega, by omega, by omega⟩)
  · -- k3 = 3
    by_cases hs12 : 1 ≤ s12
    · by_cases hs13 : 2 ≤ s13
      · -- Core 7: (3, 1, 1, 2, 0, 0, 0)
        refine Or.inr (Or.inr ⟨3, 1, 1, 2, 0, 0, 0, by omega, by omega, by omega, by omega,
          by omega, by omega, by omega, by unfold Inv3Cond; omega⟩)
      · -- s12 = s23 = s13 = 1 ⇒ all pair scores = 6 ⇒ must be Tier 2 ⇒ p1+p2+p3 ≥ 1
        have ht2 : Tier2Arith 3 s12 s23 s13 p1 p2 p3 := by
          rcases ht with h2 | ⟨hmin, _, _, _, _⟩
          · exact h2
          · simp only [psArith] at hmin; split_ifs at hmin <;> omega
        have hm := ht2.2.2.2
        by_cases hp1 : 1 ≤ p1
        · refine Or.inr (Or.inr ⟨3, 1, 1, 1, 1, 0, 0, by omega, by omega, by omega, by omega,
            by omega, by omega, by omega, by unfold Inv3Cond; omega⟩)
        · by_cases hp2 : 1 ≤ p2
          · refine Or.inr (Or.inr ⟨3, 1, 1, 1, 0, 1, 0, by omega, by omega, by omega, by omega,
              by omega, by omega, by omega, by unfold Inv3Cond; omega⟩)
          · refine Or.inr (Or.inr ⟨3, 1, 1, 1, 0, 0, 1, by omega, by omega, by omega, by omega,
              by omega, by omega, by omega, by unfold Inv3Cond; omega⟩)
    · -- s12 = 0 ⇒ ps12 ≤ 5 ⇒ must be Tier 3
      have ht3 : Tier3Arith 3 s12 s23 s13 p1 p2 p3 := by
        rcases ht with ⟨h12, _, _, _⟩ | h3
        · omega
        · exact h3
      rcases ht3 with ⟨_, hd1, hd2, hd3, hsz⟩
      have hs23_1 : 1 ≤ s23 := by split_ifs at hsz <;> omega
      by_cases hs23_2 : 2 ≤ s23
      · -- Core 5: (3, 0, 2, 2, 0, 0, 0)
        refine Or.inr (Or.inr ⟨3, 0, 2, 2, 0, 0, 0, by omega, by omega, by omega, by omega,
          by omega, by omega, by omega, by unfold Inv3Cond; omega⟩)
      · by_cases hs13_2 : 2 ≤ s13
        · -- Core 4: (3, 0, 1, 2, 0, 1, 0)
          refine Or.inr (Or.inr ⟨3, 0, 1, 2, 0, 1, 0, by omega, by omega, by omega, by omega,
            by omega, by omega, by omega, by unfold Inv3Cond; omega⟩)
        · -- Core 3: (3, 0, 1, 1, 1, 1, 0)
          refine Or.inr (Or.inr ⟨3, 0, 1, 1, 1, 1, 0, by omega, by omega, by omega, by omega,
            by omega, by omega, by omega, by unfold Inv3Cond; omega⟩)

/-- `Covered`, `Tier2Arith`, and `Tier3Arith` are invariant under all `S₃` hub permutations,
so `covered_of_ordered` lifts to arbitrary `(s12, s23, s13)`. -/
private lemma covered_of_k3_le3 {k3 s12 s23 s13 p1 p2 p3 : ℕ}
    (hk3 : k3 ≤ 3)
    (ht : Tier2Arith k3 s12 s23 s13 p1 p2 p3 ∨ Tier3Arith k3 s12 s23 s13 p1 p2 p3) :
    Covered k3 s12 s23 s13 p1 p2 p3 := by
  -- Helper: swapping h1 ↔ h2 maps (s12, s23, s13, p1, p2, p3) ↦ (s12, s13, s23, p2, p1, p3)
  have swap12_cov : ∀ {a b c d e f},
      Covered k3 a c b e d f → Covered k3 a b c d e f := by
    intro a b c d e f hc
    rcases hc with ⟨h1, h2, h3⟩ | ⟨h0, h1, h2, h3, h4, h5, h6⟩ |
      ⟨v0, v1, v2, v3, v4, v5, v6, l0, l1, l2, l3, l4, l5, l6, hinv⟩
    · exact Or.inl ⟨h1, h3, h2⟩
    · exact Or.inr (Or.inl ⟨h0, h1, h3, h2, h5, h4, h6⟩)
    · refine Or.inr (Or.inr ⟨v0, v1, v3, v2, v5, v4, v6, l0, l1, l3, l2, l5, l4, l6, ?_⟩)
      unfold Inv3Cond at hinv ⊢; omega
  -- Helper: swapping h1 ↔ h3 maps (s12, s23, s13, p1, p2, p3) ↦ (s23, s12, s13, p3, p2, p1)
  have swap13_cov : ∀ {a b c d e f},
      Covered k3 b a c f e d → Covered k3 a b c d e f := by
    intro a b c d e f hc
    rcases hc with ⟨h1, h2, h3⟩ | ⟨h0, h1, h2, h3, h4, h5, h6⟩ |
      ⟨v0, v1, v2, v3, v4, v5, v6, l0, l1, l2, l3, l4, l5, l6, hinv⟩
    · exact Or.inl ⟨h2, h1, h3⟩
    · exact Or.inr (Or.inl ⟨h0, h2, h1, h3, h6, h5, h4⟩)
    · refine Or.inr (Or.inr ⟨v0, v2, v1, v3, v6, v5, v4, l0, l2, l1, l3, l6, l5, l4, ?_⟩)
      unfold Inv3Cond at hinv ⊢; omega
  have swap12_ht : ∀ {a b c d e f},
      (Tier2Arith k3 a b c d e f ∨ Tier3Arith k3 a b c d e f) →
      (Tier2Arith k3 a c b e d f ∨ Tier3Arith k3 a c b e d f) := by
    intro a b c d e f h
    rcases h with ⟨h1, h2, h3, hm⟩ | ⟨hmin, hd1, hd2, hd3, hsz⟩
    · left; refine ⟨?_, ?_, ?_, by omega⟩ <;> simp only [psArith] at h1 h2 h3 ⊢ <;> omega
    · right; refine ⟨?_, by omega, by omega, by omega, by omega⟩
      simp only [psArith] at hmin ⊢; omega
  have swap13_ht : ∀ {a b c d e f},
      (Tier2Arith k3 a b c d e f ∨ Tier3Arith k3 a b c d e f) →
      (Tier2Arith k3 b a c f e d ∨ Tier3Arith k3 b a c f e d) := by
    intro a b c d e f h
    rcases h with ⟨h1, h2, h3, hm⟩ | ⟨hmin, hd1, hd2, hd3, hsz⟩
    · left; refine ⟨?_, ?_, ?_, by omega⟩ <;> simp only [psArith] at h1 h2 h3 ⊢ <;> omega
    · right; refine ⟨?_, by omega, by omega, by omega, by omega⟩
      simp only [psArith] at hmin ⊢; omega
  -- 6-way total order on (s12, s23, s13)
  by_cases h1 : s12 ≤ s23
  · by_cases h2 : s23 ≤ s13
    · exact covered_of_ordered hk3 h1 h2 ht
    · by_cases h3 : s12 ≤ s13
      · exact swap12_cov (covered_of_ordered hk3 h3 (by omega) (swap12_ht ht))
      · exact swap12_cov (swap13_cov (covered_of_ordered hk3 (by omega) h1 (swap13_ht (swap12_ht ht))))
  · by_cases h2 : s12 ≤ s13
    · exact swap13_cov (covered_of_ordered hk3 (by omega) h2 (swap13_ht ht))
    · by_cases h3 : s23 ≤ s13
      · exact swap13_cov (swap12_cov (covered_of_ordered hk3 h3 (by omega) (swap12_ht (swap13_ht ht))))
      · exact swap13_cov (swap12_cov (swap13_cov (covered_of_ordered hk3 (by omega) (by omega)
          (swap13_ht (swap12_ht (swap13_ht ht))))))

/-- Any `ZoneSystem` whose sizes are `Covered` is unsolvable at `C = 3`. -/
private lemma covered_unsat {G : SimpleGraph V} (zs : ZoneSystem G)
    (hc : Covered zs.W0.card zs.W1.card zs.W2.card zs.W3.card zs.W4.card zs.W5.card zs.W6.card) :
    ¬ Solvable G 3 := by
  rcases hc with ⟨h1, h2, h3⟩ | ⟨h0, h1, h2, h3, h4, h5, h6⟩ |
    ⟨v0, v1, v2, v3, v4, v5, v6, l0, l1, l2, l3, l4, l5, l6, hinv⟩
  · obtain ⟨zs', c0, c1, c2, c3, c4, c5, c6⟩ :=
      zs.shrink 0 3 3 3 0 0 0 (Nat.zero_le _) h1 h2 h3 (Nat.zero_le _) (Nat.zero_le _) (Nat.zero_le _)
    exact inv4_core9_unsat zs' c0 c1 c2 c3 c4 c5 c6
  · obtain ⟨zs', c0, c1, c2, c3, c4, c5, c6⟩ :=
      zs.shrink 2 1 1 1 1 1 1 h0 h1 h2 h3 h4 h5 h6
    exact inv8_core8_unsat zs' c0 c1 c2 c3 c4 c5 c6
  · obtain ⟨zs', c0, c1, c2, c3, c4, c5, c6⟩ :=
      zs.shrink v0 v1 v2 v3 v4 v5 v6 l0 l1 l2 l3 l4 l5 l6
    rw [← c0, ← c1, ← c2, ← c3, ← c4, ← c5, ← c6] at hinv
    exact inv3_unsat zs' hinv

/-- Build the canonical Venn-zone `ZoneSystem` from 3 distinct hubs and prove exact arithmetic
matching with `pairScore`, `Tier2Fires`, and `Tier3Fires` under `Safe G {h1, h2, h3}`. -/
private lemma venn_zone_system (G : SimpleGraph V) [DecidableRel G.Adj]
    (h1 h2 h3 : V) (h12 : h1 ≠ h2) (h13 : h1 ≠ h3) (h23 : h2 ≠ h3)
    (hC_safe : Safe G {h1, h2, h3}) :
    ∃ zs : ZoneSystem G,
      (Tier2Fires G h1 h2 h3 →
        Tier2Arith zs.W0.card zs.W1.card zs.W2.card zs.W3.card zs.W4.card zs.W5.card zs.W6.card) ∧
      (Tier3Fires G h1 h2 h3 →
        Tier3Arith zs.W0.card zs.W1.card zs.W2.card zs.W3.card zs.W4.card zs.W5.card zs.W6.card) := by
  let C3 : Finset V := {h1, h2, h3}
  let sat : Finset V := univ \ C3
  let W0 := sat.filter (fun v => G.Adj h1 v ∧ G.Adj h2 v ∧ G.Adj h3 v)
  let W1 := sat.filter (fun v => G.Adj h1 v ∧ G.Adj h2 v ∧ ¬ G.Adj h3 v)
  let W2 := sat.filter (fun v => ¬ G.Adj h1 v ∧ G.Adj h2 v ∧ G.Adj h3 v)
  let W3 := sat.filter (fun v => G.Adj h1 v ∧ ¬ G.Adj h2 v ∧ G.Adj h3 v)
  let W4 := sat.filter (fun v => G.Adj h1 v ∧ ¬ G.Adj h2 v ∧ ¬ G.Adj h3 v)
  let W5 := sat.filter (fun v => ¬ G.Adj h1 v ∧ G.Adj h2 v ∧ ¬ G.Adj h3 v)
  let W6 := sat.filter (fun v => ¬ G.Adj h1 v ∧ ¬ G.Adj h2 v ∧ G.Adj h3 v)
  have hnot_mem : ∀ c ∈ C3, ∀ (p : V → Prop) [DecidablePred p], c ∉ sat.filter p := by
    intro c hc p _ h
    exact (mem_sdiff.mp (mem_filter.mp h).1).2 hc
  have hdisj_filt : ∀ (p q : V → Prop) [DecidablePred p] [DecidablePred q],
      (∀ v, p v → q v → False) → Disjoint (sat.filter p) (sat.filter q) := by
    intro p q _ _ hpq
    rw [Finset.disjoint_left]
    intro v hv1 hv2
    exact hpq v (mem_filter.mp hv1).2 (mem_filter.mp hv2).2
  let zs : ZoneSystem G := {
    h1 := h1, h2 := h2, h3 := h3
    h12 := h12, h13 := h13, h23 := h23
    W0 := W0, W1 := W1, W2 := W2, W3 := W3, W4 := W4, W5 := W5, W6 := W6
    h1_not := ⟨hnot_mem h1 (by simp [C3]) _, hnot_mem h1 (by simp [C3]) _,
      hnot_mem h1 (by simp [C3]) _, hnot_mem h1 (by simp [C3]) _,
      hnot_mem h1 (by simp [C3]) _, hnot_mem h1 (by simp [C3]) _,
      hnot_mem h1 (by simp [C3]) _⟩
    h2_not := ⟨hnot_mem h2 (by simp [C3]) _, hnot_mem h2 (by simp [C3]) _,
      hnot_mem h2 (by simp [C3]) _, hnot_mem h2 (by simp [C3]) _,
      hnot_mem h2 (by simp [C3]) _, hnot_mem h2 (by simp [C3]) _,
      hnot_mem h2 (by simp [C3]) _⟩
    h3_not := ⟨hnot_mem h3 (by simp [C3]) _, hnot_mem h3 (by simp [C3]) _,
      hnot_mem h3 (by simp [C3]) _, hnot_mem h3 (by simp [C3]) _,
      hnot_mem h3 (by simp [C3]) _, hnot_mem h3 (by simp [C3]) _,
      hnot_mem h3 (by simp [C3]) _⟩
    disj01 := hdisj_filt _ _ (fun _ a b => b.2.2 a.2.2)
    disj02 := hdisj_filt _ _ (fun _ a b => b.1 a.1)
    disj03 := hdisj_filt _ _ (fun _ a b => b.2.1 a.2.1)
    disj04 := hdisj_filt _ _ (fun _ a b => b.2.1 a.2.1)
    disj05 := hdisj_filt _ _ (fun _ a b => b.1 a.1)
    disj06 := hdisj_filt _ _ (fun _ a b => b.1 a.1)
    disj12 := hdisj_filt _ _ (fun _ a b => b.1 a.1)
    disj13 := hdisj_filt _ _ (fun _ a b => b.2.1 a.2.1)
    disj14 := hdisj_filt _ _ (fun _ a b => b.2.1 a.2.1)
    disj15 := hdisj_filt _ _ (fun _ a b => b.1 a.1)
    disj16 := hdisj_filt _ _ (fun _ a b => b.1 a.1)
    disj23 := hdisj_filt _ _ (fun _ a b => a.1 b.1)
    disj24 := hdisj_filt _ _ (fun _ a b => a.1 b.1)
    disj25 := hdisj_filt _ _ (fun _ a b => b.2.2 a.2.2)
    disj26 := hdisj_filt _ _ (fun _ a b => b.2.1 a.2.1)
    disj34 := hdisj_filt _ _ (fun _ a b => b.2.2 a.2.2)
    disj35 := hdisj_filt _ _ (fun _ a b => b.1 a.1)
    disj36 := hdisj_filt _ _ (fun _ a b => b.1 a.1)
    disj45 := hdisj_filt _ _ (fun _ a b => b.1 a.1)
    disj46 := hdisj_filt _ _ (fun _ a b => b.1 a.1)
    disj56 := hdisj_filt _ _ (fun _ a b => b.2.1 a.2.1)
    adj0 := fun _ hx => (mem_filter.mp hx).2
    adj1 := fun _ hx => ⟨(mem_filter.mp hx).2.1, (mem_filter.mp hx).2.2.1⟩
    adj2 := fun _ hx => ⟨(mem_filter.mp hx).2.2.1, (mem_filter.mp hx).2.2.2⟩
    adj3 := fun _ hx => ⟨(mem_filter.mp hx).2.1, (mem_filter.mp hx).2.2.2⟩
    adj4 := fun _ hx => (mem_filter.mp hx).2.1
    adj5 := fun _ hx => (mem_filter.mp hx).2.2.1
    adj6 := fun _ hx => (mem_filter.mp hx).2.2.2
  }
  -- Because C3 is an independent set, every neighbor of h_i lies in sat = univ \ C3.
  have hadj_sat : ∀ c ∈ C3, ∀ v, G.Adj c v → v ∈ sat := by
    intro c hc v hcv
    refine mem_sdiff.mpr ⟨mem_univ v, fun hvC => hC_safe c hc v hvC hcv⟩
  let n1 := univ.filter (fun v => G.Adj h1 v)
  let n2 := univ.filter (fun v => G.Adj h2 v)
  let n3 := univ.filter (fun v => G.Adj h3 v)
  have hn1_mem : ∀ v, v ∈ n1 ↔ v ∈ sat ∧ G.Adj h1 v := fun v => by
    simp only [n1, mem_filter, mem_univ, true_and]
    exact ⟨fun h => ⟨hadj_sat h1 (by simp [C3]) v h, h⟩, fun h => h.2⟩
  have hn2_mem : ∀ v, v ∈ n2 ↔ v ∈ sat ∧ G.Adj h2 v := fun v => by
    simp only [n2, mem_filter, mem_univ, true_and]
    exact ⟨fun h => ⟨hadj_sat h2 (by simp [C3]) v h, h⟩, fun h => h.2⟩
  have hn3_mem : ∀ v, v ∈ n3 ↔ v ∈ sat ∧ G.Adj h3 v := fun v => by
    simp only [n3, mem_filter, mem_univ, true_and]
    exact ⟨fun h => ⟨hadj_sat h3 (by simp [C3]) v h, h⟩, fun h => h.2⟩
  -- Exact pairScore identities
  have hps12 : pairScore G h1 h2 = psArith W0.card W1.card W3.card W4.card W2.card W5.card := by
    have hi : n1 ∩ n2 = W0 ∪ W1 := by
      ext v; simp only [mem_inter, mem_union, hn1_mem, hn2_mem, W0, W1, mem_filter]
      by_cases ha1 : G.Adj h1 v <;> by_cases ha2 : G.Adj h2 v <;> by_cases ha3 : G.Adj h3 v <;>
        simp [ha1, ha2, ha3]
    have hd1 : n1 \ n2 = W3 ∪ W4 := by
      ext v; simp only [mem_sdiff, mem_union, hn1_mem, hn2_mem, W3, W4, mem_filter]
      by_cases ha1 : G.Adj h1 v <;> by_cases ha2 : G.Adj h2 v <;> by_cases ha3 : G.Adj h3 v <;>
        simp [ha1, ha2, ha3]
    have hd2 : n2 \ n1 = W2 ∪ W5 := by
      ext v; simp only [mem_sdiff, mem_union, hn1_mem, hn2_mem, W2, W5, mem_filter]
      by_cases ha1 : G.Adj h1 v <;> by_cases ha2 : G.Adj h2 v <;> by_cases ha3 : G.Adj h3 v <;>
        simp [ha1, ha2, ha3]
    have hc1 : (n1 \ n2).Nonempty ↔ 0 < W3.card + W4.card := by
      rw [hd1, ← Finset.card_pos, Finset.card_union_of_disjoint zs.disj34]
    have hc2 : (n2 \ n1).Nonempty ↔ 0 < W2.card + W5.card := by
      rw [hd2, ← Finset.card_pos, Finset.card_union_of_disjoint zs.disj25]
    simp only [pairScore, psArith]
    change (n1 ∩ n2).card + (if (n1 \ n2).Nonempty then 1 else 0) + (if (n2 \ n1).Nonempty then 1 else 0) = _
    rw [hi, Finset.card_union_of_disjoint zs.disj01, if_congr hc1 rfl rfl, if_congr hc2 rfl rfl]
  have hps23 : pairScore G h2 h3 = psArith W0.card W2.card W1.card W5.card W3.card W6.card := by
    have hi : n2 ∩ n3 = W0 ∪ W2 := by
      ext v; simp only [mem_inter, mem_union, hn2_mem, hn3_mem, W0, W2, mem_filter]
      by_cases ha1 : G.Adj h1 v <;> by_cases ha2 : G.Adj h2 v <;> by_cases ha3 : G.Adj h3 v <;>
        simp [ha1, ha2, ha3]
    have hd1 : n2 \ n3 = W1 ∪ W5 := by
      ext v; simp only [mem_sdiff, mem_union, hn2_mem, hn3_mem, W1, W5, mem_filter]
      by_cases ha1 : G.Adj h1 v <;> by_cases ha2 : G.Adj h2 v <;> by_cases ha3 : G.Adj h3 v <;>
        simp [ha1, ha2, ha3]
    have hd2 : n3 \ n2 = W3 ∪ W6 := by
      ext v; simp only [mem_sdiff, mem_union, hn2_mem, hn3_mem, W3, W6, mem_filter]
      by_cases ha1 : G.Adj h1 v <;> by_cases ha2 : G.Adj h2 v <;> by_cases ha3 : G.Adj h3 v <;>
        simp [ha1, ha2, ha3]
    have hc1 : (n2 \ n3).Nonempty ↔ 0 < W1.card + W5.card := by
      rw [hd1, ← Finset.card_pos, Finset.card_union_of_disjoint zs.disj15]
    have hc2 : (n3 \ n2).Nonempty ↔ 0 < W3.card + W6.card := by
      rw [hd2, ← Finset.card_pos, Finset.card_union_of_disjoint zs.disj36]
    simp only [pairScore, psArith]
    change (n2 ∩ n3).card + (if (n2 \ n3).Nonempty then 1 else 0) + (if (n3 \ n2).Nonempty then 1 else 0) = _
    rw [hi, Finset.card_union_of_disjoint zs.disj02, if_congr hc1 rfl rfl, if_congr hc2 rfl rfl]
  have hps13 : pairScore G h1 h3 = psArith W0.card W3.card W1.card W4.card W2.card W6.card := by
    have hi : n1 ∩ n3 = W0 ∪ W3 := by
      ext v; simp only [mem_inter, mem_union, hn1_mem, hn3_mem, W0, W3, mem_filter]
      by_cases ha1 : G.Adj h1 v <;> by_cases ha2 : G.Adj h2 v <;> by_cases ha3 : G.Adj h3 v <;>
        simp [ha1, ha2, ha3]
    have hd1 : n1 \ n3 = W1 ∪ W4 := by
      ext v; simp only [mem_sdiff, mem_union, hn1_mem, hn3_mem, W1, W4, mem_filter]
      by_cases ha1 : G.Adj h1 v <;> by_cases ha2 : G.Adj h2 v <;> by_cases ha3 : G.Adj h3 v <;>
        simp [ha1, ha2, ha3]
    have hd2 : n3 \ n1 = W2 ∪ W6 := by
      ext v; simp only [mem_sdiff, mem_union, hn1_mem, hn3_mem, W2, W6, mem_filter]
      by_cases ha1 : G.Adj h1 v <;> by_cases ha2 : G.Adj h2 v <;> by_cases ha3 : G.Adj h3 v <;>
        simp [ha1, ha2, ha3]
    have hc1 : (n1 \ n3).Nonempty ↔ 0 < W1.card + W4.card := by
      rw [hd1, ← Finset.card_pos, Finset.card_union_of_disjoint zs.disj14]
    have hc2 : (n3 \ n1).Nonempty ↔ 0 < W2.card + W6.card := by
      rw [hd2, ← Finset.card_pos, Finset.card_union_of_disjoint zs.disj26]
    simp only [pairScore, psArith]
    change (n1 ∩ n3).card + (if (n1 \ n3).Nonempty then 1 else 0) + (if (n3 \ n1).Nonempty then 1 else 0) = _
    rw [hi, Finset.card_union_of_disjoint zs.disj03, if_congr hc1 rfl rfl, if_congr hc2 rfl rfl]
  -- Exact degree and mConstr identities
  have hdeg1 : n1.card = W0.card + W1.card + W3.card + W4.card := by
    have heq : n1 = W0 ∪ W1 ∪ W3 ∪ W4 := by
      ext v; simp only [hn1_mem, mem_union, W0, W1, W3, W4, mem_filter]
      by_cases ha1 : G.Adj h1 v <;> by_cases ha2 : G.Adj h2 v <;> by_cases ha3 : G.Adj h3 v <;>
        simp [ha1, ha2, ha3]
    rw [heq,
        Finset.card_union_of_disjoint (Finset.disjoint_union_left.mpr ⟨Finset.disjoint_union_left.mpr ⟨zs.disj04, zs.disj14⟩, zs.disj34⟩),
        Finset.card_union_of_disjoint (Finset.disjoint_union_left.mpr ⟨zs.disj03, zs.disj13⟩),
        Finset.card_union_of_disjoint zs.disj01]
  have hdeg2 : n2.card = W0.card + W1.card + W2.card + W5.card := by
    have heq : n2 = W0 ∪ W1 ∪ W2 ∪ W5 := by
      ext v; simp only [hn2_mem, mem_union, W0, W1, W2, W5, mem_filter]
      by_cases ha1 : G.Adj h1 v <;> by_cases ha2 : G.Adj h2 v <;> by_cases ha3 : G.Adj h3 v <;>
        simp [ha1, ha2, ha3]
    rw [heq,
        Finset.card_union_of_disjoint (Finset.disjoint_union_left.mpr ⟨Finset.disjoint_union_left.mpr ⟨zs.disj05, zs.disj15⟩, zs.disj25⟩),
        Finset.card_union_of_disjoint (Finset.disjoint_union_left.mpr ⟨zs.disj02, zs.disj12⟩),
        Finset.card_union_of_disjoint zs.disj01]
  have hdeg3 : n3.card = W0.card + W2.card + W3.card + W6.card := by
    have heq : n3 = W0 ∪ W2 ∪ W3 ∪ W6 := by
      ext v; simp only [hn3_mem, mem_union, W0, W2, W3, W6, mem_filter]
      by_cases ha1 : G.Adj h1 v <;> by_cases ha2 : G.Adj h2 v <;> by_cases ha3 : G.Adj h3 v <;>
        simp [ha1, ha2, ha3]
    rw [heq,
        Finset.card_union_of_disjoint (Finset.disjoint_union_left.mpr ⟨Finset.disjoint_union_left.mpr ⟨zs.disj06, zs.disj26⟩, zs.disj36⟩),
        Finset.card_union_of_disjoint (Finset.disjoint_union_left.mpr ⟨zs.disj03, zs.disj23⟩),
        Finset.card_union_of_disjoint zs.disj02]
  have hmConstr : (sat.filter (fun v => G.Adj h1 v ∨ G.Adj h2 v ∨ G.Adj h3 v)).card =
      W0.card + W1.card + W2.card + W3.card + W4.card + W5.card + W6.card := by
    have heq : sat.filter (fun v => G.Adj h1 v ∨ G.Adj h2 v ∨ G.Adj h3 v) =
        W0 ∪ W1 ∪ W2 ∪ W3 ∪ W4 ∪ W5 ∪ W6 := by
      ext v
      simp only [mem_filter, mem_union, W0, W1, W2, W3, W4, W5, W6]
      by_cases ha1 : G.Adj h1 v <;> by_cases ha2 : G.Adj h2 v <;> by_cases ha3 : G.Adj h3 v <;>
        simp [ha1, ha2, ha3]
    rw [heq,
        Finset.card_union_of_disjoint (Finset.disjoint_union_left.mpr ⟨Finset.disjoint_union_left.mpr ⟨Finset.disjoint_union_left.mpr ⟨Finset.disjoint_union_left.mpr ⟨Finset.disjoint_union_left.mpr ⟨zs.disj06, zs.disj16⟩, zs.disj26⟩, zs.disj36⟩, zs.disj46⟩, zs.disj56⟩),
        Finset.card_union_of_disjoint (Finset.disjoint_union_left.mpr ⟨Finset.disjoint_union_left.mpr ⟨Finset.disjoint_union_left.mpr ⟨Finset.disjoint_union_left.mpr ⟨zs.disj05, zs.disj15⟩, zs.disj25⟩, zs.disj35⟩, zs.disj45⟩),
        Finset.card_union_of_disjoint (Finset.disjoint_union_left.mpr ⟨Finset.disjoint_union_left.mpr ⟨Finset.disjoint_union_left.mpr ⟨zs.disj04, zs.disj14⟩, zs.disj24⟩, zs.disj34⟩),
        Finset.card_union_of_disjoint (Finset.disjoint_union_left.mpr ⟨Finset.disjoint_union_left.mpr ⟨zs.disj03, zs.disj13⟩, zs.disj23⟩),
        Finset.card_union_of_disjoint (Finset.disjoint_union_left.mpr ⟨zs.disj02, zs.disj12⟩),
        Finset.card_union_of_disjoint zs.disj01]
  refine ⟨zs, ?_, ?_⟩
  · intro ht2
    dsimp only [Tier2Fires] at ht2
    rcases ht2 with ⟨hmin, hm⟩
    rw [hps12, hps23, hps13] at hmin
    change 7 ≤ (sat.filter (fun v => G.Adj h1 v ∨ G.Adj h2 v ∨ G.Adj h3 v)).card at hm
    rw [hmConstr] at hm
    dsimp only [zs]
    exact ⟨by omega, by omega, by omega, hm⟩
  · intro ht3
    dsimp only [Tier3Fires] at ht3
    rcases ht3 with ⟨hmin, hd, hsz⟩
    rw [hps12, hps23, hps13] at hmin
    change 5 ≤ min n1.card (min n2.card n3.card) at hd
    rw [hdeg1, hdeg2, hdeg3] at hd
    dsimp only [zs]
    exact ⟨hmin, by omega, by omega, by omega, hsz⟩

/-- **Unconditional Tier 2 Soundness (all `n ∈ ℕ`):** for any graph `G` with an independent
3-hub core `{h1, h2, h3}`, if `Tier2Fires G h1 h2 h3` holds then `(G, 3)` is unsolvable. -/
theorem tier2_soundness (G : SimpleGraph V) [DecidableRel G.Adj]
    (h1 h2 h3 : V) (h12 : h1 ≠ h2) (h13 : h1 ≠ h3) (h23 : h2 ≠ h3)
    (hC_safe : Safe G {h1, h2, h3})
    (ht2 : Tier2Fires G h1 h2 h3) :
    ¬ Solvable G 3 := by
  obtain ⟨zs, h2a, _⟩ := venn_zone_system G h1 h2 h3 h12 h13 h23 hC_safe
  have ht2a := h2a ht2
  by_cases hk4 : 4 ≤ zs.W0.card
  · exact k3_ge4_tier2_unsat zs hk4 ht2a
  · exact covered_unsat zs (covered_of_k3_le3 (by omega) (Or.inl ht2a))

/-- **Unconditional Tier 3 Soundness (all `n ∈ ℕ`):** for any graph `G` with an independent
3-hub core `{h1, h2, h3}`, if `Tier3Fires G h1 h2 h3` holds then `(G, 3)` is unsolvable. -/
theorem tier3_soundness (G : SimpleGraph V) [DecidableRel G.Adj]
    (h1 h2 h3 : V) (h12 : h1 ≠ h2) (h13 : h1 ≠ h3) (h23 : h2 ≠ h3)
    (hC_safe : Safe G {h1, h2, h3})
    (ht3 : Tier3Fires G h1 h2 h3) :
    ¬ Solvable G 3 := by
  obtain ⟨zs, _, h3a⟩ := venn_zone_system G h1 h2 h3 h12 h13 h23 hC_safe
  have ht3a := h3a ht3
  exact covered_unsat zs (covered_of_k3_le3 (tier3Arith_k3_le3 ht3a) (Or.inr ht3a))

/-! ## 5. Bipartite Dual-Scan Sufficiency (Dropping `Safe G {h1, h2, h3}`) -/

/-- If `pairScore G h1 h2 ≥ 5` (in fact `≥ 3` suffices), `h1` and `h2` share a common neighbor,
so in any bipartition `(A, univ \ A)` they must lie on the same side and cannot be adjacent. -/
theorem pairScore_ge5_same_side (G : SimpleGraph V) [DecidableRel G.Adj]
    (A : Finset V) (hA : Safe G A) (hAc : Safe G (univ \ A))
    (h1 h2 : V) (hps : 5 ≤ pairScore G h1 h2) :
    ((h1 ∈ A ∧ h2 ∈ A) ∨ (h1 ∈ univ \ A ∧ h2 ∈ univ \ A)) ∧ ¬ G.Adj h1 h2 := by
  let n1 := univ.filter (fun v => G.Adj h1 v)
  let n2 := univ.filter (fun v => G.Adj h2 v)
  have hps_le : pairScore G h1 h2 ≤ (n1 ∩ n2).card + 2 := by
    dsimp only [pairScore, n1, n2]
    split_ifs <;> omega
  have hne : (n1 ∩ n2).Nonempty := Finset.card_pos.mp (by omega)
  rcases hne with ⟨w, hw⟩
  rw [mem_inter] at hw
  have hadj1 : G.Adj h1 w := (mem_filter.mp hw.1).2
  have hadj2 : G.Adj h2 w := (mem_filter.mp hw.2).2
  by_cases hwA : w ∈ A
  · have h1_notA : h1 ∉ A := fun h1A => hA h1 h1A w hwA hadj1
    have h2_notA : h2 ∉ A := fun h2A => hA h2 h2A w hwA hadj2
    have h1Ac : h1 ∈ univ \ A := mem_sdiff.mpr ⟨mem_univ h1, h1_notA⟩
    have h2Ac : h2 ∈ univ \ A := mem_sdiff.mpr ⟨mem_univ h2, h2_notA⟩
    exact ⟨Or.inr ⟨h1Ac, h2Ac⟩, hAc h1 h1Ac h2 h2Ac⟩
  · have hwAc : w ∈ univ \ A := mem_sdiff.mpr ⟨mem_univ w, hwA⟩
    have h1A : h1 ∈ A := by
      by_contra h1_notA
      exact hAc h1 (mem_sdiff.mpr ⟨mem_univ h1, h1_notA⟩) w hwAc hadj1
    have h2A : h2 ∈ A := by
      by_contra h2_notA
      exact hAc h2 (mem_sdiff.mpr ⟨mem_univ h2, h2_notA⟩) w hwAc hadj2
    exact ⟨Or.inl ⟨h1A, h2A⟩, hA h1 h1A h2 h2A⟩

private lemma core_one_sided_of_ge5 (G : SimpleGraph V) [DecidableRel G.Adj]
    (A : Finset V) (hA : Safe G A) (hAc : Safe G (univ \ A))
    (h1 h2 h3 : V) (h12 : 5 ≤ pairScore G h1 h2) (h23 : 5 ≤ pairScore G h2 h3) :
    ({h1, h2, h3} ⊆ A ∨ {h1, h2, h3} ⊆ univ \ A) ∧ Safe G {h1, h2, h3} := by
  have hs12 := (pairScore_ge5_same_side G A hA hAc h1 h2 h12).1
  have hs23 := (pairScore_ge5_same_side G A hA hAc h2 h3 h23).1
  have hside : {h1, h2, h3} ⊆ A ∨ {h1, h2, h3} ⊆ univ \ A := by
    rcases hs12 with ⟨h1A, h2A⟩ | ⟨h1Ac, h2Ac⟩ <;>
      rcases hs23 with ⟨_, h3A⟩ | ⟨h2Ac', h3Ac⟩
    · left
      intro x hx
      simp only [mem_insert, mem_singleton] at hx
      rcases hx with rfl | rfl | rfl <;> assumption
    · exfalso; exact (mem_sdiff.mp h2Ac').2 h2A
    · exfalso; exact (mem_sdiff.mp h2Ac).2 (by assumption)
    · right
      intro x hx
      simp only [mem_insert, mem_singleton] at hx
      rcases hx with rfl | rfl | rfl <;> assumption
  refine ⟨hside, ?_⟩
  rcases hside with hsub | hsub
  · exact fun u hu v hv => hA u (hsub hu) v (hsub hv)
  · exact fun u hu v hv => hAc u (hsub hu) v (hsub hv)

/-- In any bipartition `(A, univ \ A)`, a `Tier2Fires` core `{h1, h2, h3}` lies entirely on
one side of the bipartition and is therefore an independent set. -/
theorem tier2_core_one_sided (G : SimpleGraph V) [DecidableRel G.Adj]
    (A : Finset V) (hA : Safe G A) (hAc : Safe G (univ \ A))
    (h1 h2 h3 : V) (ht2 : Tier2Fires G h1 h2 h3) :
    ({h1, h2, h3} ⊆ A ∨ {h1, h2, h3} ⊆ univ \ A) ∧ Safe G {h1, h2, h3} := by
  dsimp only [Tier2Fires] at ht2
  have hmin := ht2.1
  exact core_one_sided_of_ge5 G A hA hAc h1 h2 h3 (by omega) (by omega)

/-- In any bipartition `(A, univ \ A)`, a `Tier3Fires` core `{h1, h2, h3}` lies entirely on
one side of the bipartition and is therefore an independent set. -/
theorem tier3_core_one_sided (G : SimpleGraph V) [DecidableRel G.Adj]
    (A : Finset V) (hA : Safe G A) (hAc : Safe G (univ \ A))
    (h1 h2 h3 : V) (ht3 : Tier3Fires G h1 h2 h3) :
    ({h1, h2, h3} ⊆ A ∨ {h1, h2, h3} ⊆ univ \ A) ∧ Safe G {h1, h2, h3} := by
  dsimp only [Tier3Fires] at ht3
  have hmin := ht3.1
  exact core_one_sided_of_ge5 G A hA hAc h1 h2 h3 (by omega) (by omega)

/-- **Bipartite Tier 2 Soundness (dropping `Safe G {h1, h2, h3}`):** for any bipartite graph `G`
and 3 distinct hubs `h1, h2, h3`, if `Tier2Fires G h1 h2 h3` holds then `(G, 3)` is unsolvable. -/
theorem bipartite_tier2_soundness (G : SimpleGraph V) [DecidableRel G.Adj]
    (h1 h2 h3 : V) (h12 : h1 ≠ h2) (h13 : h1 ≠ h3) (h23 : h2 ≠ h3)
    (hbip : Bipartite G)
    (ht2 : Tier2Fires G h1 h2 h3) :
    ¬ Solvable G 3 := by
  rcases hbip with ⟨A, hA, hAc⟩
  have hC_safe := (tier2_core_one_sided G A hA hAc h1 h2 h3 ht2).2
  exact tier2_soundness G h1 h2 h3 h12 h13 h23 hC_safe ht2

/-- **Bipartite Tier 3 Soundness (dropping `Safe G {h1, h2, h3}`):** for any bipartite graph `G`
and 3 distinct hubs `h1, h2, h3`, if `Tier3Fires G h1 h2 h3` holds then `(G, 3)` is unsolvable. -/
theorem bipartite_tier3_soundness (G : SimpleGraph V) [DecidableRel G.Adj]
    (h1 h2 h3 : V) (h12 : h1 ≠ h2) (h13 : h1 ≠ h3) (h23 : h2 ≠ h3)
    (hbip : Bipartite G)
    (ht3 : Tier3Fires G h1 h2 h3) :
    ¬ Solvable G 3 := by
  rcases hbip with ⟨A, hA, hAc⟩
  have hC_safe := (tier3_core_one_sided G A hA hAc h1 h2 h3 ht3).2
  exact tier3_soundness G h1 h2 h3 h12 h13 h23 hC_safe ht3

end PairExclusion
