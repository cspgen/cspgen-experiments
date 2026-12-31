import Mathlib.Algebra.BigOperators.Fin
import Mathlib.Algebra.BigOperators.Group.Finset.Basic
import Mathlib.Combinatorics.SimpleGraph.Basic
import Mathlib.Data.Finset.Card
import Mathlib.Data.Finset.Max
import Mathlib.Data.Finset.Powerset
import Mathlib.Data.Fintype.BigOperators
import Mathlib.Data.Fintype.Card
import Mathlib.Data.Nat.Choose.Sum
import Mathlib.Tactic.DeriveFintype
import Mathlib.Tactic.FinCases
import Mathlib.Tactic.Linarith
import Mathlib.Tactic.Ring
import Mathlib.Tactic.Tauto

/-!
# MacroDAG Fan-Out Calibration Soundness

Formalizes the Wave S3 integer affine calibration implemented in
`theories/macro_dag.py` (`_solve_for_x`, `_resolve_unit_bounds`,
`_compute_backward_bounds`) and `scripts/macro_dag/synthesize_dag.py`
(`_align_pair_exclusion_sat_target`, `_solve_unsat_x`, `_solve_upstream_x`,
`_compute_unsat_source_target`, `_verify_fanout_sibling_safety`).

Main results:
1. Exact integer inversion (`solveForX_pos_iff`, `solveForX_neg_iff`,
   `solveUnsatX_pos_iff`, `solveUnsatX_neg_iff`) and equivalence with Python's
   floor-division (`Int.fdiv`) and single-step UNSAT adjustment.
2. Mixed-sign fan-out interval calibration: existence and completeness
   (`exists_sat_fanout_iff`, `exists_unsat_fanout_iff`), constructive
   witnesses (`resolveWitness_mem`, `pickUnsatWitness_sound`), and Wave S3
   sibling-margin guard soundness (`waveS3Guard_sound`).
3. Multi-hop upstream inversion (`solveChainUnsat_iff`) and passive-relay
   monotonicity / TC4 single-UNSAT-unit preservation (`tc4_single_unsat_unit`).
4. `pair_exclusion` odd-parity alignment (`x ≥ 3` odd): exact interval
   existence (`exists_oddValid_inInterval_iff`) and soundness of SAT/UNSAT
   parity shifts (`alignSatTarget_sound`, `alignUnsatTarget_sound`).
-/

namespace MacroDAGCalibration

/-! ## 1. Affine Edges and Exact Integer Inversion -/

/-- A linear inject edge `y = scale * x + offset` into a unit with threshold `threshold`. -/
structure AffineEdge where
  scale : Int
  offset : Int
  threshold : Int
  scale_ne_zero : scale ≠ 0

namespace AffineEdge

/-- Evaluate the affine transfer `scale * x + offset`. -/
def eval (e : AffineEdge) (x : Int) : Int :=
  e.scale * x + e.offset

/-- Edge satisfaction: injected bound meets or exceeds the downstream threshold. -/
def Sat (e : AffineEdge) (x : Int) : Prop :=
  e.threshold ≤ e.eval x

/-- Edge UNSAT with deficit `δ`: injected bound falls at least `δ` below threshold. -/
def UnsatDeficit (e : AffineEdge) (δ x : Int) : Prop :=
  e.eval x ≤ e.threshold - δ

theorem unsatDeficit_imp_not_sat (e : AffineEdge) {δ x : Int} (hδ : 1 ≤ δ)
    (h : e.UnsatDeficit δ x) : ¬ e.Sat x := by
  unfold UnsatDeficit Sat at *
  omega

end AffineEdge

private lemma ediv_bounds {a b : Int} (hb : 0 < b) :
    b * (a / b) ≤ a ∧ a < b * (a / b + 1) := by
  have h1 : b * (a / b) + a % b = a := Int.mul_ediv_add_emod a b
  have h2 : 0 ≤ a % b := Int.emod_nonneg a (ne_of_gt hb)
  have h3 : a % b < b := Int.emod_lt_of_pos a hb
  have h4 : b * (a / b + 1) = b * (a / b) + b := by ring
  constructor <;> linarith

/-- Exact integer inversion matching `_solve_for_x(k, scale, offset)` in `theories/macro_dag.py`:
returns min `x` with `s * x + o ≥ k` for `s > 0`, and max `x` with `s * x + o ≥ k` for `s < 0`. -/
def solveForX (k s o : Int) : Int :=
  if 0 < s then
    (k - o + s - 1) / s
  else
    (o - k) / (-s)

/-- Exact integer UNSAT inversion:
returns max `x` with `s * x + o ≤ k - δ` for `s > 0`, and min `x` with `s * x + o ≤ k - δ` for `s < 0`. -/
def solveUnsatX (k δ s o : Int) : Int :=
  if 0 < s then
    (k - δ - o) / s
  else
    (o - (k - δ) + (-s) - 1) / (-s)

theorem solveForX_eq_fdiv {k s o : Int} (hs : s < 0) :
    solveForX k s o = Int.fdiv (k - o) s := by
  have hnot : ¬ (0 < s) := by omega
  simp only [solveForX, hnot, ↓reduceIte]
  have hd : 0 < -s := by omega
  have hdn : -s ≠ 0 := by omega
  have hneg : s = -(-s) := by omega
  have hok : o - k = -(k - o) := by omega
  rw [hok, ← Int.fdiv_eq_ediv_of_nonneg _ (by omega), Int.neg_fdiv]
  conv_rhs => rw [hneg, Int.fdiv_neg hdn]
  by_cases hdvd : -s ∣ k - o <;> simp [hdvd, hdn]

theorem solveForX_pos_iff {k s o x : Int} (hs : 0 < s) :
    k ≤ s * x + o ↔ solveForX k s o ≤ x := by
  simp only [solveForX, hs, ↓reduceIte]
  obtain ⟨hle, hlt⟩ := ediv_bounds (a := k - o + s - 1) hs
  constructor
  · intro h
    have h1 : s * ((k - o + s - 1) / s) < s * (x + 1) := by nlinarith
    by_contra hge
    have : x + 1 ≤ (k - o + s - 1) / s := by omega
    have : s * (x + 1) ≤ s * ((k - o + s - 1) / s) :=
      Int.mul_le_mul_of_nonneg_left this (by omega)
    omega
  · intro h
    have h1 : s * ((k - o + s - 1) / s) ≤ s * x :=
      Int.mul_le_mul_of_nonneg_left h (by omega)
    nlinarith

theorem solveForX_neg_iff {k s o x : Int} (hs : s < 0) :
    k ≤ s * x + o ↔ x ≤ solveForX k s o := by
  have hnot : ¬ (0 < s) := by omega
  simp only [solveForX, hnot, ↓reduceIte]
  have hd : 0 < -s := by omega
  obtain ⟨hle, hlt⟩ := ediv_bounds (a := o - k) hd
  constructor
  · intro h
    have h1 : (-s) * x ≤ o - k := by nlinarith
    have h2 : (-s) * x < (-s) * ((o - k) / (-s) + 1) := by linarith
    by_contra hge
    have : (o - k) / (-s) + 1 ≤ x := by omega
    have : (-s) * ((o - k) / (-s) + 1) ≤ (-s) * x :=
      Int.mul_le_mul_of_nonneg_left this (by omega)
    omega
  · intro h
    have h1 : (-s) * x ≤ (-s) * ((o - k) / (-s)) :=
      Int.mul_le_mul_of_nonneg_left h (by omega)
    nlinarith

theorem solveUnsatX_pos_iff {k δ s o x : Int} (hs : 0 < s) :
    s * x + o ≤ k - δ ↔ x ≤ solveUnsatX k δ s o := by
  simp only [solveUnsatX, hs, ↓reduceIte]
  obtain ⟨_, hlt⟩ := ediv_bounds (a := k - δ - o) hs
  constructor
  · intro h
    have h1 : s * x < s * ((k - δ - o) / s + 1) := by linarith
    by_contra hge
    have : (k - δ - o) / s + 1 ≤ x := by omega
    have : s * ((k - δ - o) / s + 1) ≤ s * x :=
      Int.mul_le_mul_of_nonneg_left this (by omega)
    omega
  · intro h
    have hle : s * ((k - δ - o) / s) ≤ k - δ - o := Int.mul_ediv_self_le (by omega)
    have h1 : s * x ≤ s * ((k - δ - o) / s) :=
      Int.mul_le_mul_of_nonneg_left h (by omega)
    linarith

theorem solveUnsatX_neg_iff {k δ s o x : Int} (hs : s < 0) :
    s * x + o ≤ k - δ ↔ solveUnsatX k δ s o ≤ x := by
  have hnot : ¬ (0 < s) := by omega
  simp only [solveUnsatX, hnot, ↓reduceIte]
  have hd : 0 < -s := by omega
  obtain ⟨_, hlt⟩ := ediv_bounds (a := o - (k - δ) + (-s) - 1) hd
  constructor
  · intro h
    have h1 : (-s) * ((o - (k - δ) + (-s) - 1) / (-s)) < (-s) * (x + 1) := by
      have hle : (-s) * ((o - (k - δ) + (-s) - 1) / (-s)) ≤ o - (k - δ) + (-s) - 1 :=
        Int.mul_ediv_self_le (by omega)
      nlinarith
    by_contra hge
    have : x + 1 ≤ (o - (k - δ) + (-s) - 1) / (-s) := by omega
    have : (-s) * (x + 1) ≤ (-s) * ((o - (k - δ) + (-s) - 1) / (-s)) :=
      Int.mul_le_mul_of_nonneg_left this (by omega)
    omega
  · intro h
    have hle : (-s) * ((o - (k - δ) + (-s) - 1) / (-s)) ≤ o - (k - δ) + (-s) - 1 :=
      Int.mul_ediv_self_le (by omega)
    have h1 : (-s) * ((o - (k - δ) + (-s) - 1) / (-s)) ≤ (-s) * x :=
      Int.mul_le_mul_of_nonneg_left h (by omega)
    nlinarith

/-- One-step adjustment matching `_solve_unsat_x` in `scripts/macro_dag/synthesize_dag.py`. -/
def solveUnsatXPy (k δ s o : Int) : Int :=
  let x := solveForX (k - δ) s o
  if 0 < s then
    if k - δ < s * x + o then x - 1 else x
  else
    if k - δ < s * x + o then x + 1 else x

theorem solveUnsatXPy_eq_solveUnsatX {k δ s o : Int} (hs : s ≠ 0) :
    solveUnsatXPy k δ s o = solveUnsatX k δ s o := by
  by_cases hpos : 0 < s
  · set x := solveForX (k - δ) s o
    have hsat : k - δ ≤ s * x + o := (solveForX_pos_iff hpos).2 le_rfl
    have hmin : ∀ z : Int, k - δ ≤ s * z + o → x ≤ z := fun _ hz => (solveForX_pos_iff hpos).1 hz
    set u := solveUnsatX k δ s o
    have hunsat : s * u + o ≤ k - δ := (solveUnsatX_pos_iff hpos).2 le_rfl
    have hmax : ∀ z : Int, s * z + o ≤ k - δ → z ≤ u := fun _ hz => (solveUnsatX_pos_iff hpos).1 hz
    simp only [solveUnsatXPy, hpos, ↓reduceIte]
    change (if k - δ < s * x + o then x - 1 else x) = u
    split_ifs with hgt
    · have hle : x - 1 ≤ u := hmax (x - 1) (by
        by_contra hcontra
        have : k - δ ≤ s * (x - 1) + o := by omega
        have := hmin (x - 1) this
        omega)
      have hge : u ≤ x - 1 := by
        by_contra hcontra
        have : x ≤ u := by omega
        have : s * x ≤ s * u := Int.mul_le_mul_of_nonneg_left this (by omega)
        omega
      omega
    · have heq : s * x + o = k - δ := by omega
      have hle : x ≤ u := hmax x (by omega)
      have hge : x ≤ u := hle
      have hxu : x ≤ u := hle
      have hsu : k - δ ≤ s * u + o := by
        have : s * x ≤ s * u := Int.mul_le_mul_of_nonneg_left hxu (by omega)
        omega
      have hmin_u : x ≤ u := hmin u hsu
      have : s * u + o = k - δ := by omega
      have : s * (u - x) = 0 := by linarith
      have : u - x = 0 := (mul_eq_zero.mp this).resolve_left (by omega)
      omega
  · have hneg : s < 0 := by omega
    set x := solveForX (k - δ) s o
    have hsat : k - δ ≤ s * x + o := (solveForX_neg_iff hneg).2 le_rfl
    have hmax_sat : ∀ z : Int, k - δ ≤ s * z + o → z ≤ x := fun _ hz => (solveForX_neg_iff hneg).1 hz
    set u := solveUnsatX k δ s o
    have hunsat : s * u + o ≤ k - δ := (solveUnsatX_neg_iff hneg).2 le_rfl
    have hmin_unsat : ∀ z : Int, s * z + o ≤ k - δ → u ≤ z := fun _ hz => (solveUnsatX_neg_iff hneg).1 hz
    simp only [solveUnsatXPy, hpos, ↓reduceIte]
    change (if k - δ < s * x + o then x + 1 else x) = u
    split_ifs with hgt
    · have hge : u ≤ x + 1 := hmin_unsat (x + 1) (by
        by_contra hcontra
        have : k - δ ≤ s * (x + 1) + o := by omega
        have := hmax_sat (x + 1) this
        omega)
      have hle : x + 1 ≤ u := by
        by_contra hcontra
        have : u ≤ x := by omega
        have : (-s) * u ≤ (-s) * x := Int.mul_le_mul_of_nonneg_left this (by omega)
        nlinarith
      omega
    · have heq : s * x + o = k - δ := by omega
      have hge : u ≤ x := hmin_unsat x (by omega)
      have hsu : k - δ ≤ s * u + o := by
        have : (-s) * u ≤ (-s) * x := Int.mul_le_mul_of_nonneg_left hge (by omega)
        nlinarith
      have : s * u + o = k - δ := by omega
      have : s * (u - x) = 0 := by linarith
      have : u - x = 0 := (mul_eq_zero.mp this).resolve_left (by omega)
      omega

/-! ## 2. Mixed-Sign Fan-Out Interval Calibration -/

/-- Closed integer interval `[lo, hi]` with optional endpoints (`none` = unbounded). -/
structure BoundInterval where
  lo : Option Int
  hi : Option Int

namespace BoundInterval

/-- Full (unconstrained) interval `(-∞, +∞)`. -/
def top : BoundInterval := ⟨none, none⟩

/-- Membership `x ∈ I`. -/
def Mem (I : BoundInterval) (x : Int) : Prop :=
  (∀ l, I.lo = some l → l ≤ x) ∧ (∀ u, I.hi = some u → x ≤ u)

/-- Interval non-emptiness condition `lo ≤ hi` (when both endpoints are present). -/
def Nonempty (I : BoundInterval) : Prop :=
  ∀ l u, I.lo = some l → I.hi = some u → l ≤ u

instance (I : BoundInterval) : Decidable I.Nonempty := by
  rcases I with ⟨lo, hi⟩
  cases lo with
  | none => exact isTrue (fun _ _ hl _ => by cases hl)
  | some l =>
      cases hi with
      | none => exact isTrue (fun _ _ _ hu => by cases hu)
      | some u =>
          if h : l ≤ u then
            exact isTrue (fun l' u' hl hu => by cases hl; cases hu; exact h)
          else
            exact isFalse (fun hne => h (hne l u rfl rfl))

/-- Tighten lower bound (`max`), matching `_propagate_edge_backward` for `scale > 0`. -/
def addLower (I : BoundInterval) (l : Int) : BoundInterval :=
  ⟨some (match I.lo with | none => l | some l0 => max l0 l), I.hi⟩

/-- Tighten upper bound (`min`), matching `_propagate_edge_backward` for `scale < 0`. -/
def addUpper (I : BoundInterval) (u : Int) : BoundInterval :=
  ⟨I.lo, some (match I.hi with | none => u | some u0 => min u0 u)⟩

/-- Intersect two closed integer intervals. -/
def intersect (I J : BoundInterval) : BoundInterval :=
  let lo := match I.lo, J.lo with
    | none, b => b
    | a, none => a
    | some a, some b => some (max a b)
  let hi := match I.hi, J.hi with
    | none, b => b
    | a, none => a
    | some a, some b => some (min a b)
  ⟨lo, hi⟩

/-- Resolve a witness from a `BoundInterval`, matching `_resolve_unit_bounds` in `theories/macro_dag.py`. -/
def resolveWitness (I : BoundInterval) : Option Int :=
  match I.lo, I.hi with
  | none, none => none
  | some l, none => some l
  | none, some u => some u
  | some l, some u => if l ≤ u then some l else none

theorem mem_top (x : Int) : top.Mem x :=
  ⟨(fun _ h => by cases h), (fun _ h => by cases h)⟩

theorem mem_addLower_iff (I : BoundInterval) (l x : Int) :
    (I.addLower l).Mem x ↔ I.Mem x ∧ l ≤ x := by
  rcases I with ⟨lo, hi⟩
  cases lo with
  | none =>
      simp only [Mem, addLower]
      constructor
      · intro ⟨h1, h2⟩
        refine ⟨⟨(fun _ h => by cases h), h2⟩, h1 l rfl⟩
      · intro ⟨⟨_, h2⟩, hlx⟩
        exact ⟨(fun _ h => by cases h; exact hlx), h2⟩
  | some l0 =>
      simp only [Mem, addLower]
      constructor
      · intro ⟨h1, h2⟩
        have hmax : max l0 l ≤ x := h1 _ rfl
        refine ⟨⟨fun l' hl' => by cases hl'; exact le_trans (le_max_left l0 l) hmax, h2⟩,
          le_trans (le_max_right l0 l) hmax⟩
      · intro ⟨⟨h1, h2⟩, hlx⟩
        refine ⟨fun l' hl' => ?_, h2⟩
        cases hl'
        exact max_le (h1 l0 rfl) hlx

theorem mem_addUpper_iff (I : BoundInterval) (u x : Int) :
    (I.addUpper u).Mem x ↔ I.Mem x ∧ x ≤ u := by
  rcases I with ⟨lo, hi⟩
  cases hi with
  | none =>
      simp only [Mem, addUpper]
      constructor
      · intro ⟨h1, h2⟩
        refine ⟨⟨h1, fun _ h => by cases h⟩, h2 u rfl⟩
      · intro ⟨⟨h1, _⟩, hxu⟩
        exact ⟨h1, fun _ h => by cases h; exact hxu⟩
  | some u0 =>
      simp only [Mem, addUpper]
      constructor
      · intro ⟨h1, h2⟩
        have hmin : x ≤ min u0 u := h2 _ rfl
        refine ⟨⟨h1, fun u' hu' => by cases hu'; exact le_trans hmin (min_le_left u0 u)⟩,
          le_trans hmin (min_le_right u0 u)⟩
      · intro ⟨⟨h1, h2⟩, hxu⟩
        refine ⟨h1, fun u' hu' => ?_⟩
        cases hu'
        exact le_min (h2 u0 rfl) hxu

theorem mem_intersect_iff (I J : BoundInterval) (x : Int) :
    (I.intersect J).Mem x ↔ I.Mem x ∧ J.Mem x := by
  rcases I with ⟨lo1, hi1⟩
  rcases J with ⟨lo2, hi2⟩
  simp only [Mem, intersect]
  cases lo1 <;> cases lo2 <;> cases hi1 <;> cases hi2 <;> simp <;> omega

theorem exists_mem_iff (I : BoundInterval) :
    (∃ x : Int, I.Mem x) ↔ I.Nonempty := by
  constructor
  · intro ⟨x, hx⟩ l u hl hu
    exact le_trans (hx.1 l hl) (hx.2 u hu)
  · intro hne
    rcases I with ⟨lo, hi⟩
    cases lo with
    | none =>
        cases hi with
        | none => exact ⟨0, ⟨(fun _ h => by cases h), (fun _ h => by cases h)⟩⟩
        | some u => exact ⟨u, ⟨(fun _ h => by cases h), (fun _ h => by cases h; exact le_rfl)⟩⟩
    | some l =>
        refine ⟨l, ⟨(fun _ h => by cases h; exact le_rfl), ?_⟩⟩
        intro u hu
        exact hne l u rfl hu

theorem resolveWitness_mem (I : BoundInterval) {x : Int}
    (h : I.resolveWitness = some x) : I.Mem x := by
  rcases I with ⟨lo, hi⟩
  cases lo with
  | none =>
      cases hi with
      | none => simp [resolveWitness] at h
      | some u =>
          simp only [resolveWitness] at h
          cases h
          exact ⟨(fun _ hl => by cases hl), (fun _ hu => by cases hu; exact le_rfl)⟩
  | some l =>
      cases hi with
      | none =>
          simp only [resolveWitness] at h
          cases h
          exact ⟨fun _ hl => by cases hl; exact le_rfl, fun _ hu => by cases hu⟩
      | some u =>
          simp only [resolveWitness] at h
          split_ifs at h with hlu
          · cases h
            exact ⟨fun _ hl => by cases hl; exact le_rfl, fun _ hu => by cases hu; exact hlu⟩

theorem resolveWitness_none_iff (I : BoundInterval) :
    I.resolveWitness = none ↔ (I = BoundInterval.top ∨ ¬ I.Nonempty) := by
  rcases I with ⟨lo, hi⟩
  cases lo with
  | none =>
      cases hi with
      | none => simp [resolveWitness, top]
      | some u =>
          simp only [resolveWitness, top, Nonempty, BoundInterval.mk.injEq]
          constructor
          · intro h; cases h
          · intro h
            rcases h with ⟨_, h⟩ | h
            · cases h
            · exfalso; apply h; intro _ _ hl _; cases hl
  | some l =>
      cases hi with
      | none =>
          simp only [resolveWitness, top, Nonempty, BoundInterval.mk.injEq]
          constructor
          · intro h; cases h
          · intro h
            rcases h with ⟨h, _⟩ | h
            · cases h
            · exfalso; apply h; intro _ _ _ hu; cases hu
      | some u =>
          simp only [resolveWitness, top, Nonempty, BoundInterval.mk.injEq]
          split_ifs with hlu
          · constructor
            · intro h; cases h
            · intro h
              rcases h with ⟨h, _⟩ | h
              · cases h
              · exfalso; apply h; intro l' u' hl hu; cases hl; cases hu; exact hlu
          · constructor
            · intro _; right; intro hne; exact hlu (hne l u rfl rfl)
            · intro _; rfl

end BoundInterval

/-- Update a `BoundInterval` with the SAT constraint of edge `e`. -/
def addSatEdge (I : BoundInterval) (e : AffineEdge) : BoundInterval :=
  let xStar := solveForX e.threshold e.scale e.offset
  if 0 < e.scale then I.addLower xStar else I.addUpper xStar

/-- Aggregate SAT interval for a list of outgoing edges from a shared source. -/
def satInterval (edges : List AffineEdge) : BoundInterval :=
  edges.foldl addSatEdge BoundInterval.top

/-- Half-line interval for achieving `target.UnsatDeficit δ x`. -/
def unsatEdgeInterval (target : AffineEdge) (δ : Int) : BoundInterval :=
  let xUnsat := solveUnsatX target.threshold δ target.scale target.offset
  if 0 < target.scale then ⟨none, some xUnsat⟩ else ⟨some xUnsat, none⟩

/-- Exact feasible interval for UNSAT calibration on `target` while keeping all `siblings` SAT. -/
def unsatInterval (target : AffineEdge) (δ : Int) (siblings : List AffineEdge) : BoundInterval :=
  (satInterval siblings).intersect (unsatEdgeInterval target δ)

theorem mem_addSatEdge_iff (I : BoundInterval) (e : AffineEdge) (x : Int) :
    (addSatEdge I e).Mem x ↔ I.Mem x ∧ e.Sat x := by
  unfold addSatEdge AffineEdge.Sat AffineEdge.eval
  by_cases hpos : 0 < e.scale
  · simp only [hpos, ↓reduceIte, BoundInterval.mem_addLower_iff, solveForX_pos_iff hpos]
  · have hneg : e.scale < 0 := by have := e.scale_ne_zero; omega
    simp only [hpos, ↓reduceIte, BoundInterval.mem_addUpper_iff, solveForX_neg_iff hneg]

theorem mem_satInterval_iff (edges : List AffineEdge) (x : Int) :
    (satInterval edges).Mem x ↔ ∀ e ∈ edges, e.Sat x := by
  unfold satInterval
  suffices h : ∀ (es : List AffineEdge) (I : BoundInterval),
      (es.foldl addSatEdge I).Mem x ↔ I.Mem x ∧ ∀ e ∈ es, e.Sat x by
    rw [h]
    simp [BoundInterval.mem_top]
  intro es
  induction es with
  | nil =>
      intro I
      simp
  | cons e es ih =>
      intro I
      simp only [List.foldl_cons, ih, mem_addSatEdge_iff, List.mem_cons, forall_eq_or_imp]
      tauto

theorem exists_sat_fanout_iff (edges : List AffineEdge) :
    (∃ x : Int, ∀ e ∈ edges, e.Sat x) ↔ (satInterval edges).Nonempty := by
  simp_rw [← mem_satInterval_iff]
  exact BoundInterval.exists_mem_iff (satInterval edges)

theorem mem_unsatEdgeInterval_iff (target : AffineEdge) (δ x : Int) :
    (unsatEdgeInterval target δ).Mem x ↔ target.UnsatDeficit δ x := by
  unfold unsatEdgeInterval AffineEdge.UnsatDeficit AffineEdge.eval
  by_cases hpos : 0 < target.scale
  · simp only [hpos, ↓reduceIte, BoundInterval.Mem]
    constructor
    · intro ⟨_, h2⟩
      exact (solveUnsatX_pos_iff hpos).2 (h2 _ rfl)
    · intro h
      exact ⟨(fun _ hl => by cases hl), (fun _ hu => by cases hu; exact (solveUnsatX_pos_iff hpos).1 h)⟩
  · have hneg : target.scale < 0 := by have := target.scale_ne_zero; omega
    simp only [hpos, ↓reduceIte, BoundInterval.Mem]
    constructor
    · intro ⟨h1, _⟩
      exact (solveUnsatX_neg_iff hneg).2 (h1 _ rfl)
    · intro h
      exact ⟨fun _ hl => by cases hl; exact (solveUnsatX_neg_iff hneg).1 h, fun _ hu => by cases hu⟩

theorem mem_unsatInterval_iff (target : AffineEdge) (δ : Int) (siblings : List AffineEdge) (x : Int) :
    (unsatInterval target δ siblings).Mem x ↔
      target.UnsatDeficit δ x ∧ ∀ w ∈ siblings, w.Sat x := by
  unfold unsatInterval
  rw [BoundInterval.mem_intersect_iff, mem_satInterval_iff, mem_unsatEdgeInterval_iff]
  tauto

theorem exists_unsat_fanout_iff (target : AffineEdge) (δ : Int) (siblings : List AffineEdge) :
    (∃ x : Int, target.UnsatDeficit δ x ∧ ∀ w ∈ siblings, w.Sat x) ↔
      (unsatInterval target δ siblings).Nonempty := by
  simp_rw [← mem_unsatInterval_iff]
  exact BoundInterval.exists_mem_iff (unsatInterval target δ siblings)

/-- Constructive UNSAT witness selector. Returns the smallest feasible integer `x` when the feasible
interval is bounded below, otherwise the largest. -/
def pickUnsatWitness (target : AffineEdge) (δ : Int) (siblings : List AffineEdge) : Option Int :=
  (unsatInterval target δ siblings).resolveWitness

theorem pickUnsatWitness_sound {target : AffineEdge} {δ : Int} {siblings : List AffineEdge}
    {x : Int} (h : pickUnsatWitness target δ siblings = some x) :
    target.UnsatDeficit δ x ∧ ∀ w ∈ siblings, w.Sat x :=
  (mem_unsatInterval_iff target δ siblings x).1
    (BoundInterval.resolveWitness_mem _ h)

theorem pickUnsatWitness_complete (target : AffineEdge) (δ : Int) (siblings : List AffineEdge)
    (hex : ∃ x : Int, target.UnsatDeficit δ x ∧ ∀ w ∈ siblings, w.Sat x) :
    ∃ x : Int, pickUnsatWitness target δ siblings = some x ∧
      target.UnsatDeficit δ x ∧ ∀ w ∈ siblings, w.Sat x := by
  have hne : (unsatInterval target δ siblings).Nonempty :=
    (exists_unsat_fanout_iff target δ siblings).1 hex
  have hnot_top : unsatInterval target δ siblings ≠ BoundInterval.top := by
    unfold unsatInterval unsatEdgeInterval
    by_cases hpos : 0 < target.scale
    · simp only [hpos, ↓reduceIte, BoundInterval.intersect, BoundInterval.top]
      cases (satInterval siblings).hi <;> simp
    · simp only [hpos, ↓reduceIte, BoundInterval.intersect, BoundInterval.top]
      cases (satInterval siblings).lo <;> simp
  have hnot_none : pickUnsatWitness target δ siblings ≠ none := by
    unfold pickUnsatWitness
    rw [ne_eq, BoundInterval.resolveWitness_none_iff]
    intro h
    rcases h with htop | hno
    · exact hnot_top htop
    · exact hno hne
  cases hres : pickUnsatWitness target δ siblings with
  | none => exact absurd hres hnot_none
  | some x => exact ⟨x, rfl, pickUnsatWitness_sound hres⟩

/-- Wave S3 extreme target candidate (`_compute_unsat_source_target` single-hop case)
coupled with `_verify_fanout_sibling_safety`. -/
def targetExtreme (target : AffineEdge) (δ : Int) : Int :=
  solveUnsatX target.threshold δ target.scale target.offset

theorem waveS3Guard_sound (target : AffineEdge) (δ : Int) (siblings : List AffineEdge)
    (hguard : ∀ w ∈ siblings, w.threshold ≤ w.eval (targetExtreme target δ)) :
    target.UnsatDeficit δ (targetExtreme target δ) ∧
      ∀ w ∈ siblings, w.Sat (targetExtreme target δ) := by
  refine ⟨?_, hguard⟩
  unfold targetExtreme AffineEdge.UnsatDeficit AffineEdge.eval
  by_cases hpos : 0 < target.scale
  · exact (solveUnsatX_pos_iff hpos).2 le_rfl
  · have hneg : target.scale < 0 := by have := target.scale_ne_zero; omega
    exact (solveUnsatX_neg_iff hneg).2 le_rfl

/-- When all siblings share the sign of `target.scale`, `targetExtreme` is complete:
if any valid UNSAT `x` exists, `targetExtreme` itself passes the sibling guard. -/
theorem waveS3Guard_complete_same_sign (target : AffineEdge) (δ : Int)
    (siblings : List AffineEdge)
    (hsame : ∀ w ∈ siblings, (0 < target.scale → 0 < w.scale) ∧ (target.scale < 0 → w.scale < 0))
    (hex : ∃ x : Int, target.UnsatDeficit δ x ∧ ∀ w ∈ siblings, w.Sat x) :
    ∀ w ∈ siblings, w.Sat (targetExtreme target δ) := by
  rcases hex with ⟨x, hx_unsat, hx_sib⟩
  intro w hw
  have hwx := hx_sib w hw
  unfold AffineEdge.Sat AffineEdge.eval at hwx ⊢
  unfold targetExtreme
  by_cases hpos : 0 < target.scale
  · have hx_le : x ≤ solveUnsatX target.threshold δ target.scale target.offset :=
      (solveUnsatX_pos_iff hpos).1 hx_unsat
    have hwpos : 0 < w.scale := (hsame w hw).1 hpos
    have hmul : w.scale * x ≤ w.scale * solveUnsatX target.threshold δ target.scale target.offset :=
      Int.mul_le_mul_of_nonneg_left hx_le (by omega)
    omega
  · have hneg : target.scale < 0 := by have := target.scale_ne_zero; omega
    have hx_ge : solveUnsatX target.threshold δ target.scale target.offset ≤ x :=
      (solveUnsatX_neg_iff hneg).1 hx_unsat
    have hwneg : w.scale < 0 := (hsame w hw).2 hneg
    have hmul : (-w.scale) * solveUnsatX target.threshold δ target.scale target.offset ≤ (-w.scale) * x :=
      Int.mul_le_mul_of_nonneg_left hx_ge (by omega)
    nlinarith

/-! ## 3. Multi-Hop Upstream Inversion and Passive-Relay Monotonicity (TC4) -/

/-- Single upstream hop inversion matching `_solve_upstream_x` in `scripts/macro_dag/synthesize_dag.py`. -/
def solveUpstreamX (req s o : Int) (wantUpper : Bool) : Int × Bool :=
  if wantUpper then
    if 0 < s then (solveUnsatX req 0 s o, true) else (solveUnsatX req 0 s o, false)
  else
    if 0 < s then (solveForX req s o, false) else (solveForX req s o, true)

/-- Evaluate a directed chain of affine edges from left (source-adjacent) to right (target-adjacent). -/
def evalChain : List AffineEdge → Int → Int
  | [], x => x
  | e :: es, x => evalChain es (e.eval x)

/-- Backward UNSAT chain solver over `front ++ [last]`. -/
def solveChainUnsat (front : List AffineEdge) (last : AffineEdge) (δ : Int) : Int × Bool :=
  let init : Int × Bool := (solveUnsatX last.threshold δ last.scale last.offset, decide (0 < last.scale))
  front.foldr (fun e acc => solveUpstreamX acc.1 e.scale e.offset acc.2) init

theorem solveUpstreamX_iff (req : Int) (e : AffineEdge) (wantUpper : Bool) (x : Int) :
    (if (solveUpstreamX req e.scale e.offset wantUpper).2 then
      x ≤ (solveUpstreamX req e.scale e.offset wantUpper).1
     else
      (solveUpstreamX req e.scale e.offset wantUpper).1 ≤ x) ↔
    (if wantUpper then e.eval x ≤ req else req ≤ e.eval x) := by
  unfold solveUpstreamX AffineEdge.eval
  cases wantUpper
  · by_cases hpos : 0 < e.scale
    · simp only [Bool.false_eq_true, ↓reduceIte, hpos]
      exact (solveForX_pos_iff hpos).symm
    · have hneg : e.scale < 0 := by have := e.scale_ne_zero; omega
      simp only [Bool.false_eq_true, ↓reduceIte, hpos]
      exact (solveForX_neg_iff hneg).symm
  · by_cases hpos : 0 < e.scale
    · simp only [↓reduceIte, hpos]
      have h := solveUnsatX_pos_iff (k := req) (δ := 0) (s := e.scale) (o := e.offset) (x := x) hpos
      simpa using h.symm
    · have hneg : e.scale < 0 := by have := e.scale_ne_zero; omega
      simp only [↓reduceIte, hpos]
      have h := solveUnsatX_neg_iff (k := req) (δ := 0) (s := e.scale) (o := e.offset) (x := x) hneg
      simpa using h.symm

theorem solveChainUnsat_iff (front : List AffineEdge) (last : AffineEdge) (δ x : Int) :
    (if (solveChainUnsat front last δ).2 then
      x ≤ (solveChainUnsat front last δ).1
     else
      (solveChainUnsat front last δ).1 ≤ x) ↔
    last.UnsatDeficit δ (evalChain front x) := by
  unfold solveChainUnsat
  induction front generalizing x with
  | nil =>
      simp only [List.foldr_nil, evalChain, AffineEdge.UnsatDeficit, AffineEdge.eval]
      by_cases hpos : 0 < last.scale
      · simp only [hpos, decide_true, ↓reduceIte]
        exact (solveUnsatX_pos_iff hpos).symm
      · have hneg : last.scale < 0 := by have := last.scale_ne_zero; omega
        simp only [hpos, decide_false, Bool.false_eq_true, ↓reduceIte]
        exact (solveUnsatX_neg_iff hneg).symm
  | cons e es ih =>
      simp only [List.foldr_cons, evalChain]
      exact (solveUpstreamX_iff _ e _ x).trans (ih (e.eval x))

/-- Passive-relay MacroDAG model for a source perturbation:
every non-source unit `u` either receives an affine edge from `source` or only sees
fixed passive-relay / upstream inputs independent of the source's output `x`. -/
structure PassiveRelayFanout (U : Type*) where
  source : U
  target : U
  source_ne_target : source ≠ target
  edgeFromSource : U → Option AffineEdge
  targetEdge : AffineEdge
  target_edge_eq : edgeFromSource target = some targetEdge
  otherUnitSat : U → Prop

namespace PassiveRelayFanout

variable {U : Type*}

/-- Whether unit `u` is SAT when `source` outputs `x`. -/
def UnitSat (M : PassiveRelayFanout U) (x : Int) (u : U) : Prop :=
  match M.edgeFromSource u with
  | some e => e.Sat x
  | none => M.otherUnitSat u

/-- Passive-relay monotonicity (non-child invariance): units without an incoming edge
from `source` have identical SAT status under any two source outputs `x1` and `x2`. -/
theorem nonChild_invariant (M : PassiveRelayFanout U) {u : U}
    (hno : M.edgeFromSource u = none) (x1 x2 : Int) :
    M.UnitSat x1 u ↔ M.UnitSat x2 u := by
  simp [UnitSat, hno]

/-- Direct-child monotonicity: for positive-scale children, increasing `x` preserves SAT;
for negative-scale children, decreasing `x` preserves SAT. -/
theorem child_monotone (M : PassiveRelayFanout U) {u : U} {e : AffineEdge}
    (he : M.edgeFromSource u = some e) {x1 x2 : Int}
    (hdir : (0 < e.scale → x1 ≤ x2) ∧ (e.scale < 0 → x2 ≤ x1)) :
    M.UnitSat x1 u → M.UnitSat x2 u := by
  simp only [UnitSat, he, AffineEdge.Sat, AffineEdge.eval]
  intro h1
  by_cases hpos : 0 < e.scale
  · have hle : x1 ≤ x2 := hdir.1 hpos
    have : e.scale * x1 ≤ e.scale * x2 := Int.mul_le_mul_of_nonneg_left hle (by omega)
    omega
  · have hneg : e.scale < 0 := by have := e.scale_ne_zero; omega
    have hle : x2 ≤ x1 := hdir.2 hneg
    have : (-e.scale) * x2 ≤ (-e.scale) * x1 := Int.mul_le_mul_of_nonneg_left hle (by omega)
    nlinarith

/-- **TC4 Single-UNSAT-Unit Preservation:**
If all units are SAT in the SAT twin `x_sat`, and the UNSAT twin `x_unsat` induces
deficit `δ ≥ 1` on `targetEdge` while keeping every non-target sibling child of `source`
at or above its threshold, then `target` is the **unique** UNSAT unit under `x_unsat`. -/
theorem tc4_single_unsat_unit (M : PassiveRelayFanout U) {δ x_sat x_unsat : Int}
    (hδ : 1 ≤ δ)
    (hsat_all : ∀ u, M.UnitSat x_sat u)
    (htarget : M.targetEdge.UnsatDeficit δ x_unsat)
    (hsiblings : ∀ u e, u ≠ M.target → M.edgeFromSource u = some e → e.Sat x_unsat) :
    ¬ M.UnitSat x_unsat M.target ∧ ∀ u, u ≠ M.target → M.UnitSat x_unsat u := by
  constructor
  · unfold UnitSat
    rw [M.target_edge_eq]
    exact M.targetEdge.unsatDeficit_imp_not_sat hδ htarget
  · intro u hu
    cases h : M.edgeFromSource u with
    | none =>
        have h1 : M.UnitSat x_sat u := hsat_all u
        exact (M.nonChild_invariant h x_sat x_unsat).1 h1
    | some e =>
        simp only [UnitSat, h]
        exact hsiblings u e hu h

end PassiveRelayFanout

/-! ## 4. `pair_exclusion` Odd-Parity Alignment (`x ≥ 3` odd) -/

/-- Valid `pair_exclusion` `L_min` target: odd integer at least `3`. -/
def IsOddValid (x : Int) : Prop :=
  x % 2 = 1 ∧ 3 ≤ x

/-- Align `x` upward to the least odd integer `≥ x`. -/
def alignOddUp (x : Int) : Int :=
  if x % 2 = 0 then x + 1 else x

/-- Align `x` downward to the greatest odd integer `≤ x`. -/
def alignOddDown (x : Int) : Int :=
  if x % 2 = 0 then x - 1 else x

theorem alignOddUp_spec (x : Int) :
    alignOddUp x % 2 = 1 ∧ x ≤ alignOddUp x ∧ ∀ y : Int, y % 2 = 1 → x ≤ y → alignOddUp x ≤ y := by
  unfold alignOddUp
  split_ifs with hev
  · refine ⟨by omega, by omega, ?_⟩
    intro y hy hxy
    omega
  · refine ⟨by omega, le_rfl, ?_⟩
    intro y _ hxy
    exact hxy

theorem alignOddDown_spec (x : Int) :
    alignOddDown x % 2 = 1 ∧ alignOddDown x ≤ x ∧ ∀ y : Int, y % 2 = 1 → y ≤ x → y ≤ alignOddDown x := by
  unfold alignOddDown
  split_ifs with hev
  · refine ⟨by omega, by omega, ?_⟩
    intro y hy hyx
    omega
  · refine ⟨by omega, le_rfl, ?_⟩
    intro y _ hyx
    exact hyx

/-- Least odd integer `≥ 3` satisfying the lower bound of `I`. -/
def oddValidLower (I : BoundInterval) : Int :=
  max 3 (match I.lo with | none => 3 | some l => alignOddUp l)

theorem oddValidLower_isOddValid (I : BoundInterval) : IsOddValid (oddValidLower I) := by
  rcases I with ⟨lo, hi⟩
  unfold oddValidLower IsOddValid
  cases lo with
  | none => dsimp only; omega
  | some l =>
      dsimp only
      have hspec := (alignOddUp_spec l).1
      by_cases h3 : 3 ≤ alignOddUp l <;> omega

/-- Exact existence criterion for an odd integer `x ≥ 3` inside `BoundInterval I`. -/
theorem exists_oddValid_inInterval_iff (I : BoundInterval) :
    (∃ x : Int, IsOddValid x ∧ I.Mem x) ↔
      (∀ u : Int, I.hi = some u → oddValidLower I ≤ alignOddDown u) := by
  constructor
  · intro ⟨x, ⟨hxodd, hx3⟩, hxmem⟩ u hu
    have hxu : x ≤ u := hxmem.2 u hu
    have hx_le_down : x ≤ alignOddDown u := (alignOddDown_spec u).2.2 x hxodd hxu
    have hlow_le_x : oddValidLower I ≤ x := by
      unfold oddValidLower
      cases hlo : I.lo with
      | none => exact max_le hx3 hx3
      | some l =>
          have hlx : l ≤ x := hxmem.1 l hlo
          exact max_le hx3 ((alignOddUp_spec l).2.2 x hxodd hlx)
    exact le_trans hlow_le_x hx_le_down
  · intro hbound
    refine ⟨oddValidLower I, oddValidLower_isOddValid I, ?_, ?_⟩
    · intro l hl
      unfold oddValidLower
      rw [hl]
      exact le_trans (alignOddUp_spec l).2.1 (le_max_right _ _)
    · intro u hu
      exact le_trans (hbound u hu) (alignOddDown_spec u).2.1

/-- Constructive odd-valid selector returning `oddValidLower I` when feasible. -/
def pickOddValidWitness (I : BoundInterval) : Option Int :=
  let cand := oddValidLower I
  match I.hi with
  | none => some cand
  | some u => if cand ≤ alignOddDown u then some cand else none

theorem pickOddValidWitness_sound {I : BoundInterval} {x : Int}
    (h : pickOddValidWitness I = some x) : IsOddValid x ∧ I.Mem x := by
  unfold pickOddValidWitness at h
  cases hhi : I.hi with
  | none =>
      simp only [hhi] at h
      cases h
      refine ⟨oddValidLower_isOddValid I, ?_, fun _ hu => by rw [hhi] at hu; cases hu⟩
      intro l hl
      unfold oddValidLower
      rw [hl]
      exact le_trans (alignOddUp_spec l).2.1 (le_max_right _ _)
  | some u =>
      simp only [hhi] at h
      split_ifs at h with hle
      · cases h
        refine ⟨oddValidLower_isOddValid I, ?_, ?_⟩
        · intro l hl
          unfold oddValidLower
          rw [hl]
          exact le_trans (alignOddUp_spec l).2.1 (le_max_right _ _)
        · intro u' hu'
          rw [hhi] at hu'
          cases hu'
          exact le_trans hle (alignOddDown_spec u).2.1

theorem pickOddValidWitness_complete {I : BoundInterval}
    (hex : ∃ x : Int, IsOddValid x ∧ I.Mem x) :
    ∃ x : Int, pickOddValidWitness I = some x ∧ IsOddValid x ∧ I.Mem x := by
  have hbound := (exists_oddValid_inInterval_iff I).1 hex
  unfold pickOddValidWitness
  cases hhi : I.hi with
  | none =>
      exact ⟨oddValidLower I, rfl, pickOddValidWitness_sound (by simp [pickOddValidWitness, hhi])⟩
  | some u =>
      have hle : oddValidLower I ≤ alignOddDown u := hbound u hhi
      refine ⟨oddValidLower I, ?_, ?_⟩
      · simp [hle]
      · exact pickOddValidWitness_sound (by simp [pickOddValidWitness, hhi, hle])

/-- Odd-parity alignment matching `_align_pair_exclusion_sat_target` in
`scripts/macro_dag/synthesize_dag.py`. -/
def alignSatTarget (edgeScale xRaw : Int) : Int :=
  if 0 < edgeScale then alignOddUp xRaw else alignOddDown xRaw

theorem alignSatTarget_sound (e : AffineEdge) {xRaw : Int}
    (hraw : e.Sat xRaw)
    (hmin : 3 ≤ alignSatTarget e.scale xRaw) :
    IsOddValid (alignSatTarget e.scale xRaw) ∧ e.Sat (alignSatTarget e.scale xRaw) := by
  unfold alignSatTarget AffineEdge.Sat AffineEdge.eval at *
  by_cases hpos : 0 < e.scale
  · simp only [hpos, ↓reduceIte] at hmin ⊢
    have hup := alignOddUp_spec xRaw
    refine ⟨⟨hup.1, hmin⟩, ?_⟩
    have hmul : e.scale * xRaw ≤ e.scale * alignOddUp xRaw :=
      Int.mul_le_mul_of_nonneg_left hup.2.1 (by omega)
    omega
  · have hneg : e.scale < 0 := by have := e.scale_ne_zero; omega
    simp only [hpos, ↓reduceIte] at hmin ⊢
    have hdn := alignOddDown_spec xRaw
    refine ⟨⟨hdn.1, hmin⟩, ?_⟩
    have hmul : (-e.scale) * alignOddDown xRaw ≤ (-e.scale) * xRaw :=
      Int.mul_le_mul_of_nonneg_left hdn.2.1 (by omega)
    nlinarith

/-- When `scale > 0` and `xSat ≥ 5` is odd, `xSat - 2` remains odd `≥ 3` (minimum UNSAT twin). -/
theorem pairExclusion_unsat_step_ge_five {xSat : Int} (hodd : IsOddValid xSat) (h5 : 5 ≤ xSat) :
    IsOddValid (xSat - 2) := by
  rcases hodd with ⟨hmod, _⟩
  exact ⟨by omega, by omega⟩

/-- Odd-parity alignment for UNSAT chain targets matching `_compute_unsat_source_target`:
if `wantUpper = true`, round down; if `wantUpper = false`, round up. -/
def alignUnsatTarget (req : Int) (wantUpper : Bool) : Int :=
  if wantUpper then alignOddDown req else alignOddUp req

theorem alignUnsatTarget_sound (front : List AffineEdge) (last : AffineEdge) (δ : Int)
    (h3 : 3 ≤ alignUnsatTarget (solveChainUnsat front last δ).1 (solveChainUnsat front last δ).2) :
    let res := solveChainUnsat front last δ
    let xUnsat := alignUnsatTarget res.1 res.2
    IsOddValid xUnsat ∧ last.UnsatDeficit δ (evalChain front xUnsat) := by
  set res := solveChainUnsat front last δ
  set xUnsat := alignUnsatTarget res.1 res.2
  have hodd : xUnsat % 2 = 1 := by
    unfold xUnsat alignUnsatTarget
    cases res.2
    · exact (alignOddUp_spec res.1).1
    · exact (alignOddDown_spec res.1).1
  refine ⟨⟨hodd, h3⟩, ?_⟩
  rw [← solveChainUnsat_iff]
  change (if res.2 then xUnsat ≤ res.1 else res.1 ≤ xUnsat)
  unfold xUnsat alignUnsatTarget
  cases hwu : res.2
  · simp only [Bool.false_eq_true, ↓reduceIte]
    exact (alignOddUp_spec res.1).2.1
  · simp only [↓reduceIte]
    exact (alignOddDown_spec res.1).2.1

end MacroDAGCalibration
