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
# Pair-exclusion river crossing — core model

Formal model of the bipartite pair-exclusion puzzles in
`experiments/summary/pair_exclusion_bipartite.md` matching the canonical Python
BFS / NetworkX semantics in `theories/pair_exclusion/solver_nx.py` and
`theories/pair_exclusion/prefilter.py`.

* Objects are the elements of a finite type `V` (the `n` non-escort objects).
* `G : SimpleGraph V` is the predation graph: an edge `{u, v}` forbids `u` and `v`
  sharing a bank while the escort is on the other bank.
* The escort (farmer) rows the boat; the boat carries at most `C` non-escort objects.
* The escort may cross alone (empty cargo) in either direction.
* After each crossing, the bank the escort just left (now unattended) must be `Safe`.
* Start: everything and the escort on the left. Goal: left bank empty, escort on the right.
* `L_min` is the minimum number of one-way crossings (= length of the plan list).
-/

namespace PairExclusion

open Finset

variable {V : Type*} [Fintype V] [DecidableEq V]

/-- A set of objects is safe (an independent set of `G`). -/
def Safe (G : SimpleGraph V) (s : Finset V) : Prop :=
  ∀ u ∈ s, ∀ v ∈ s, ¬ G.Adj u v

instance (G : SimpleGraph V) [DecidableRel G.Adj] (s : Finset V) : Decidable (Safe G s) := by
  unfold Safe; infer_instance

/-- Puzzle state: the objects on the left bank and whether the escort is on the left. -/
@[ext]
structure State (V : Type*) where
  left : Finset V
  escL : Bool
  deriving DecidableEq

/-- Initial state: everything (and the escort) on the left bank. -/
def State.init : State V := ⟨univ, true⟩

/-- Objects on the escort's current bank. -/
def State.here (s : State V) : Finset V :=
  if s.escL then s.left else univ \ s.left

/-- Effect of the escort crossing with cargo `S`. -/
def State.move (s : State V) (S : Finset V) : State V :=
  if s.escL then ⟨s.left \ S, false⟩ else ⟨s.left ∪ S, true⟩

/-- Cargo `S` is a legal crossing from state `s` at capacity `C`:
it lies on the escort's bank, fits in the boat, and the bank left behind is safe. -/
def Legal (G : SimpleGraph V) (C : ℕ) (s : State V) (S : Finset V) : Prop :=
  S ⊆ s.here ∧ S.card ≤ C ∧ Safe G (s.here \ S)

instance (G : SimpleGraph V) [DecidableRel G.Adj] (C : ℕ) (s : State V) (S : Finset V) :
    Decidable (Legal G C s S) := by
  unfold Legal; infer_instance

/-- `Solves G C s p`: executing the crossings `p` from `s` is legal throughout and ends in
the goal state (left bank empty, escort on the right). -/
def Solves (G : SimpleGraph V) (C : ℕ) : State V → List (Finset V) → Prop
  | s, [] => s.left = ∅ ∧ s.escL = false
  | s, S :: p => Legal G C s S ∧ Solves G C (s.move S) p

instance instDecidableSolves (G : SimpleGraph V) [DecidableRel G.Adj] (C : ℕ) :
    ∀ (s : State V) (p : List (Finset V)), Decidable (Solves G C s p)
  | s, [] => by unfold Solves; infer_instance
  | s, S :: p => by
      unfold Solves
      haveI := instDecidableSolves G C (s.move S) p
      infer_instance

/-- A valid plan: solves the puzzle from the initial state. -/
def Plan (G : SimpleGraph V) (C : ℕ) (p : List (Finset V)) : Prop :=
  Solves G C State.init p

/-- The puzzle is solvable at capacity `C`. -/
def Solvable (G : SimpleGraph V) (C : ℕ) : Prop :=
  ∃ p, Plan G C p

/-- `L` is the minimum plan length (`L_min`). -/
def IsLmin (G : SimpleGraph V) (C : ℕ) (L : ℕ) : Prop :=
  (∃ p, Plan G C p ∧ p.length = L) ∧ ∀ p, Plan G C p → L ≤ p.length

/-! ## Graph-side notions -/

/-- `K` is a vertex cover of `G`. -/
def IsVC (G : SimpleGraph V) (K : Finset V) : Prop :=
  ∀ u v, G.Adj u v → u ∈ K ∨ v ∈ K

/-- `C` is at most the vertex cover number `τ(G)`. -/
def LeTau (G : SimpleGraph V) (C : ℕ) : Prop :=
  ∀ K, IsVC G K → C ≤ K.card

/-- `τ(G) = t`: some cover has size `t` and no cover is smaller. -/
def IsTau (G : SimpleGraph V) (t : ℕ) : Prop :=
  (∃ K, IsVC G K ∧ K.card = t) ∧ LeTau G t

/-- `G` is bipartite, witnessed by a side `A` with both `A` and its complement independent. -/
def Bipartite (G : SimpleGraph V) : Prop :=
  ∃ A : Finset V, Safe G A ∧ Safe G (univ \ A)

/-- The split regime: the objects partition into two independent sets of size `≤ C`. -/
def CanSplit (G : SimpleGraph V) (C : ℕ) : Prop :=
  ∃ A : Finset V, A.card ≤ C ∧ (univ \ A).card ≤ C ∧ Safe G A ∧ Safe G (univ \ A)

instance (G : SimpleGraph V) [DecidableRel G.Adj] (C : ℕ) : Decidable (CanSplit G C) := by
  unfold CanSplit; infer_instance

/-! ## Cargo bookkeeping along a plan

`b = true` means the next crossing is a forward (left → right) crossing. -/

/-- Number of forward crossings in `p` when the first crossing has direction `b`. -/
def fwdCount : Bool → List (Finset V) → ℕ
  | _, [] => 0
  | true, _ :: p => fwdCount false p + 1
  | false, _ :: p => fwdCount true p

/-- Total forward cargo. -/
def fwdSum : Bool → List (Finset V) → ℕ
  | _, [] => 0
  | true, S :: p => fwdSum false p + S.card
  | false, _ :: p => fwdSum true p

/-- Total return cargo (`∑ |R_i|`). -/
def retSum : Bool → List (Finset V) → ℕ
  | _, [] => 0
  | true, _ :: p => retSum false p
  | false, S :: p => retSum true p + S.card

/-- Every forward crossing carries at least one object. -/
def FwdNonempty : Bool → List (Finset V) → Prop
  | _, [] => True
  | true, S :: p => S.Nonempty ∧ FwdNonempty false p
  | false, _ :: p => FwdNonempty true p

end PairExclusion
