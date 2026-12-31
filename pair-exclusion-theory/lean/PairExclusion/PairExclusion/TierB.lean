import PairExclusion.TierA

/-!
# Tier B: Moderate Theorems, Repaired Proofs, and Document Bug Counterexamples

1. `empty_lmin`, `empty_lmin_zero`: Empty predation (`G = ⊥`, `C = 1`) achieves
   `L_min = 2n - 1` for `n ≥ 1` (and `L_min = 1` for `n = 0`).
2. `star_unsolvable_cap_one`: Star `K_{1,k}` (`k ≥ 3`) is unsolvable at `C = 1` (§3.2).
3. `lmin_three_iff_canSplit_of_two_mul_le`, `bipartite_lmin_three_iff_canSplit`:
   Repaired Split Characterisation (Q1, §3.1).
4. `split_counterexample_k14`: Shows `L_min = 3` does NOT imply `CanSplit` when `C > τ`
   (`K_{1,4}` at `C = 3`), even with `n > C`.
5. `split_lemma_counterexample_p3`: Refutes §3.1's prerequisite lemma claim that any
   3-crossing backtracking plan has a non-backtracking variant (`P_3` at `C = 2`).
6. `dual_scan_counterexample`: Refutes §7.3A's claim that bipartite minimum vertex
   covers can always be found inside one bipartition side (`K_{1,2} + K_{1,2} + edge`).
-/

namespace PairExclusion

open Finset

variable {V : Type*} [Fintype V] [DecidableEq V]

/-! ## 1. Empty Predation `E = ∅`, `C = 1` (§3.1 Q7) -/

omit [Fintype V] [DecidableEq V] in
/-- For empty predation `⊥`, any state is safe. -/
@[simp]
lemma safe_bot (s : Finset V) : Safe (⊥ : SimpleGraph V) s := by
  intro u _ v _ huv
  exact huv

/-- Constructive schedule moving a list of distinct elements one-by-one at `C = 1`
for empty predation `⊥`: `[{x₀}, ∅, {x₁}, ∅, ..., {x_{m-1}}]`. -/
def emptySchedule : List V → List (Finset V)
  | [] => []
  | [x] => [{x}]
  | x :: y :: xs => {x} :: ∅ :: emptySchedule (y :: xs)

omit [Fintype V] [DecidableEq V] in
lemma emptySchedule_length : ∀ (l : List V), l ≠ [] → (emptySchedule l).length = 2 * l.length - 1
  | [], h => absurd rfl h
  | [x], _ => by simp [emptySchedule]
  | x :: y :: xs, _ => by
      have ih := emptySchedule_length (y :: xs) (by simp)
      simp only [emptySchedule, List.length_cons] at ih ⊢
      omega

lemma emptySchedule_solves (s : Finset V) :
    ∀ (l : List V), l.Nodup → l ≠ [] → (∀ x, x ∈ s ↔ x ∈ l) →
      Solves (⊥ : SimpleGraph V) 1 ⟨s, true⟩ (emptySchedule l)
  | [], _, hne, _ => absurd rfl hne
  | [x], _, _, hmem => by
      have hs : s = {x} := by
        ext y; simp [hmem y]
      subst hs
      simp [emptySchedule, Solves, Legal, State.here, State.move]
  | x :: y :: xs, hnd, _, hmem => by
      have hnd' : (y :: xs).Nodup := (List.nodup_cons.mp hnd).2
      have hxnot : x ∉ y :: xs := (List.nodup_cons.mp hnd).1
      have hxs : x ∈ s := (hmem x).mpr (by simp)
      have hleg1 : Legal (⊥ : SimpleGraph V) 1 ⟨s, true⟩ {x} := by
        refine ⟨?_, by simp, safe_bot _⟩
        intro z hz
        simp only [mem_singleton] at hz
        subst hz
        simpa [State.here] using hxs
      have hmove1 : (State.mk s true).move {x} = ⟨s \ {x}, false⟩ := by
        simp [State.move]
      have hleg2 : Legal (⊥ : SimpleGraph V) 1 ⟨s \ {x}, false⟩ ∅ := by
        refine ⟨Finset.empty_subset _, by simp, safe_bot _⟩
      have hmove2 : (State.mk (s \ {x}) false).move ∅ = ⟨s \ {x}, true⟩ := by
        simp [State.move]
      have ih := emptySchedule_solves (s \ {x}) (y :: xs) hnd' (by simp) (fun z => by
        simp only [mem_sdiff, mem_singleton, hmem z]
        constructor
        · rintro ⟨hz, hne⟩
          rcases List.mem_cons.mp hz with rfl | hz'
          · exact absurd rfl hne
          · exact hz'
        · intro hz
          refine ⟨List.mem_cons_of_mem x hz, ?_⟩
          rintro rfl
          exact hxnot hz)
      simp only [emptySchedule, Solves]
      refine ⟨hleg1, ?_⟩
      rw [hmove1]
      refine ⟨hleg2, ?_⟩
      rw [hmove2]
      exact ih

/-- Empty predation `⊥` at `C = 1` has `L_min = 2 * n - 1` when `1 ≤ n`. -/
theorem empty_lmin (hn : 1 ≤ Fintype.card V) :
    IsLmin (⊥ : SimpleGraph V) 1 (2 * Fintype.card V - 1) := by
  constructor
  · obtain ⟨l, hnd, hmem⟩ : ∃ l : List V, l.Nodup ∧ ∀ x : V, x ∈ l :=
      ⟨Finset.univ.toList, Finset.nodup_toList _, fun x => Finset.mem_toList.mpr (mem_univ x)⟩
    have hlne : l ≠ [] := by
      intro he
      have huniv : (univ : Finset V) = ∅ :=
        Finset.eq_empty_iff_forall_notMem.mpr (fun x _ => by simpa [he] using hmem x)
      have h0 : Fintype.card V = 0 := by rw [← Finset.card_univ, huniv, Finset.card_empty]
      omega
    have hlen_l : l.length = Fintype.card V := by
      rw [← List.toFinset_card_of_nodup hnd]
      congr 1
      ext x
      simp [hmem x]
    refine ⟨emptySchedule l, ?_, ?_⟩
    · exact emptySchedule_solves univ l hnd hlne (fun x => by simp [hmem x])
    · rw [emptySchedule_length l hlne, hlen_l]
  · intro p hp
    have h := plan_capacity_floor (⊥ : SimpleGraph V) 1 p hp (by omega)
    simpa using h

/-- Edge case `n = 0`: `L_min = 1` (`[∅]` flips the escort from left to right). -/
theorem empty_lmin_zero [IsEmpty V] :
    IsLmin (⊥ : SimpleGraph V) 1 1 := by
  constructor
  · refine ⟨[∅], ?_, by simp⟩
    simp [Plan, Solves, Legal, State.init, State.here, State.move]
  · intro p hp
    cases p with
    | nil => simp [Plan, Solves, State.init] at hp
    | cons S p' => simp

/-! ## 1B. Exact `L_min` for `K_{1,1}` and `K_{1,2}` at `C = 1` -/

private lemma k11_emptySchedule_solves (G : SimpleGraph V) (u v : V)
    (hsafeL : ∀ {A : Finset V}, u ∉ A → Safe G A)
    (hsafeR : ∀ {B : Finset V}, v ∉ B → Safe G B)
    (s : Finset V) :
    ∀ (l : List V) (hne : l ≠ []), l.Nodup → (∀ x, x ∈ s ↔ x ∈ l) →
      (u ∉ s ∨ ∃ rest, l = u :: rest) → l.getLast hne = v →
      Solves G 1 ⟨s, true⟩ (emptySchedule l)
  | [], hne, _, _, _, _ => absurd rfl hne
  | [x], _, _, hmem, _, _ => by
      have hs : s = {x} := by
        ext y; simp [hmem y]
      subst hs
      simp only [emptySchedule, Solves, Legal, State.here, State.move, ite_true,
        Finset.sdiff_self, Finset.card_singleton]
      exact ⟨⟨Subset.rfl, le_refl 1, fun a ha => by simp at ha⟩, trivial, trivial⟩
  | x :: y :: xs, _, hnd, hmem, hu, hlast => by
      have hnd' : (y :: xs).Nodup := (List.nodup_cons.mp hnd).2
      have hxnot : x ∉ y :: xs := (List.nodup_cons.mp hnd).1
      have hxs : x ∈ s := (hmem x).mpr (by simp)
      have hu_sdiff : u ∉ s \ {x} := by
        rcases hu with hu | ⟨rest, hrest⟩
        · exact fun hmem' => hu (mem_sdiff.mp hmem').1
        · cases hrest
          simp
      have hv_last : (y :: xs).getLast (by simp) = v := by
        simpa [List.getLast_cons] using hlast
      have hv_mem : v ∈ y :: xs := by
        rw [← hv_last]
        exact List.getLast_mem _
      have hvx : v ≠ x := fun h => hxnot (h ▸ hv_mem)
      have hv_sdiff : v ∈ s \ {x} :=
        mem_sdiff.mpr ⟨(hmem v).mpr (List.mem_cons_of_mem x hv_mem), by simp [hvx]⟩
      have hleg1 : Legal G 1 ⟨s, true⟩ {x} := by
        refine ⟨?_, by simp, hsafeL hu_sdiff⟩
        intro z hz
        simp only [mem_singleton] at hz
        subst hz
        simpa [State.here] using hxs
      have hmove1 : (State.mk s true).move {x} = ⟨s \ {x}, false⟩ := by
        simp [State.move]
      have hleg2 : Legal G 1 ⟨s \ {x}, false⟩ ∅ := by
        refine ⟨Finset.empty_subset _, by simp, ?_⟩
        simpa [State.here] using hsafeR (by simp [hv_sdiff] : v ∉ univ \ (s \ {x}))
      have hmove2 : (State.mk (s \ {x}) false).move ∅ = ⟨s \ {x}, true⟩ := by
        simp [State.move]
      have ih := k11_emptySchedule_solves G u v hsafeL hsafeR (s \ {x}) (y :: xs) (by simp) hnd'
        (fun z => by
          simp only [mem_sdiff, mem_singleton, hmem z]
          constructor
          · rintro ⟨hz, hne⟩
            rcases List.mem_cons.mp hz with rfl | hz'
            · exact absurd rfl hne
            · exact hz'
          · intro hz
            refine ⟨List.mem_cons_of_mem x hz, ?_⟩
            rintro rfl
            exact hxnot hz)
        (Or.inl hu_sdiff) hv_last
      simp only [emptySchedule, Solves]
      refine ⟨hleg1, ?_⟩
      rw [hmove1]
      refine ⟨hleg2, ?_⟩
      rw [hmove2]
      exact ih

/-- `K_{1,1}` with `n - 2` isolated vertices (`n ≥ 2`) at `C = 1` has `L_min = 2 * n - 1`. -/
theorem k11_lmin (G : SimpleGraph V) (u v : V)
    (huv : u ≠ v)
    (hadj : ∀ a b, G.Adj a b ↔ (a = u ∧ b = v) ∨ (a = v ∧ b = u)) :
    IsLmin G 1 (2 * Fintype.card V - 1) := by
  have hsafeL : ∀ {A : Finset V}, u ∉ A → Safe G A := by
    intro A hu a ha b hb hab
    rw [hadj] at hab
    rcases hab with ⟨rfl, _⟩ | ⟨_, rfl⟩
    · exact hu ha
    · exact hu hb
  have hsafeR : ∀ {B : Finset V}, v ∉ B → Safe G B := by
    intro B hv a ha b hb hab
    rw [hadj] at hab
    rcases hab with ⟨_, rfl⟩ | ⟨rfl, _⟩
    · exact hv hb
    · exact hv ha
  constructor
  · let iso : List V := (univ \ ({u, v} : Finset V)).toList
    let l : List V := u :: (iso ++ [v])
    have hlne : l ≠ [] := by simp [l]
    have hiso_nd : iso.Nodup := Finset.nodup_toList _
    have hu_iso : u ∉ iso := by simp [iso]
    have hv_iso : v ∉ iso := by simp [iso]
    have hnd : l.Nodup := by
      simp only [l, List.nodup_cons, List.mem_append, List.mem_singleton, not_or]
      refine ⟨⟨hu_iso, huv⟩, List.nodup_append.mpr ⟨hiso_nd, List.nodup_singleton v, ?_⟩⟩
      intro a ha b hb
      simp only [List.mem_singleton] at hb
      subst hb
      rintro rfl
      exact hv_iso ha
    have hmem : ∀ x : V, x ∈ (univ : Finset V) ↔ x ∈ l := by
      intro x
      by_cases hxu : x = u <;> by_cases hxv : x = v <;> simp [l, iso, hxu, hxv]
    have hlast : l.getLast hlne = v := by
      simp [l]
    have hlen_l : l.length = Fintype.card V := by
      rw [← List.toFinset_card_of_nodup hnd]
      congr 1
      ext x
      simp [hmem x]
    refine ⟨emptySchedule l, ?_, ?_⟩
    · exact k11_emptySchedule_solves G u v hsafeL hsafeR univ l hlne hnd hmem (Or.inr ⟨iso ++ [v], rfl⟩) hlast
    · rw [emptySchedule_length l hlne, hlen_l]
  · intro p hp
    have h := plan_capacity_floor G 1 p hp (by omega)
    simpa using h

private def isoSchedule : List V → List (Finset V)
  | [] => []
  | w :: ws => {w} :: ∅ :: isoSchedule ws

omit [Fintype V] [DecidableEq V] in
private lemma isoSchedule_length : ∀ (ws : List V), (isoSchedule ws).length = 2 * ws.length
  | [] => by simp [isoSchedule]
  | _ :: ws => by
      have ih := isoSchedule_length ws
      simp only [isoSchedule, List.length_cons] at ih ⊢
      omega

private lemma k12_isoSchedule_solves (G : SimpleGraph V) (h u v : V)
    (hadj : ∀ a b, G.Adj a b ↔ (a = h ∧ (b = u ∨ b = v)) ∨ ((a = u ∨ a = v) ∧ b = h))
    (tail : List (Finset V)) :
    ∀ (ws : List V) (s : Finset V),
      ws.Nodup → h ∉ s → u ∈ s → v ∈ s →
      (∀ w ∈ ws, w ∈ s) → (∀ w ∈ ws, w ≠ h ∧ w ≠ u ∧ w ≠ v) →
      Solves G 1 ⟨s \ ws.toFinset, true⟩ tail →
      Solves G 1 ⟨s, true⟩ (isoSchedule ws ++ tail)
  | [], s, _, _, _, _, _, _, htail => by
      simpa [isoSchedule] using htail
  | w :: ws, s, hnd, hh, hu, hv, hsub, hdisj, htail => by
      have hnd' : ws.Nodup := (List.nodup_cons.mp hnd).2
      have hwnot : w ∉ ws := (List.nodup_cons.mp hnd).1
      have hws : w ∈ s := hsub w (by simp)
      have hw_neq : w ≠ h ∧ w ≠ u ∧ w ≠ v := hdisj w (by simp)
      have hh' : h ∉ s \ {w} := fun hm => hh (mem_sdiff.mp hm).1
      have hu' : u ∈ s \ {w} := mem_sdiff.mpr ⟨hu, by simp [hw_neq.2.1.symm]⟩
      have hv' : v ∈ s \ {w} := mem_sdiff.mpr ⟨hv, by simp [hw_neq.2.2.symm]⟩
      have hsafe_no_h : ∀ {A : Finset V}, h ∉ A → Safe G A := by
        intro A hhA a ha b hb hab
        rw [hadj] at hab
        rcases hab with ⟨rfl, _⟩ | ⟨_, rfl⟩
        · exact hhA ha
        · exact hhA hb
      have hsafe_no_uv : ∀ {B : Finset V}, u ∉ B → v ∉ B → Safe G B := by
        intro B huB hvB a ha b hb hab
        rw [hadj] at hab
        rcases hab with ⟨_, rfl | rfl⟩ | ⟨rfl | rfl, _⟩
        · exact huB hb
        · exact hvB hb
        · exact huB ha
        · exact hvB ha
      have hleg1 : Legal G 1 ⟨s, true⟩ {w} := by
        refine ⟨?_, by simp, hsafe_no_h hh'⟩
        intro z hz
        simp only [mem_singleton] at hz
        subst hz
        simpa [State.here] using hws
      have hmove1 : (State.mk s true).move {w} = ⟨s \ {w}, false⟩ := by
        simp [State.move]
      have hleg2 : Legal G 1 ⟨s \ {w}, false⟩ ∅ := by
        refine ⟨Finset.empty_subset _, by simp, ?_⟩
        simpa [State.here] using hsafe_no_uv (by simp [hu']) (by simp [hv'])
      have hmove2 : (State.mk (s \ {w}) false).move ∅ = ⟨s \ {w}, true⟩ := by
        simp [State.move]
      have hsdiff_eq : (s \ {w}) \ ws.toFinset = s \ (w :: ws).toFinset := by
        ext x
        simp only [mem_sdiff, List.toFinset_cons, mem_insert, mem_singleton, not_or]
        tauto
      have htail' : Solves G 1 ⟨(s \ {w}) \ ws.toFinset, true⟩ tail := by
        rwa [hsdiff_eq]
      have ih := k12_isoSchedule_solves G h u v hadj tail ws (s \ {w}) hnd' hh' hu' hv'
        (fun z hz => mem_sdiff.mpr ⟨hsub z (List.mem_cons_of_mem w hz), by
          simp only [mem_singleton]
          rintro rfl
          exact hwnot hz⟩)
        (fun z hz => hdisj z (List.mem_cons_of_mem w hz))
        htail'
      simp only [isoSchedule, List.cons_append, Solves]
      refine ⟨hleg1, ?_⟩
      rw [hmove1]
      refine ⟨hleg2, ?_⟩
      rw [hmove2]
      exact ih

private def K12NoRetInv (h u v : V) (s : State V) : Prop :=
  h ∉ s.left ∧
  (s.escL = true → u ∈ s.left ∧ v ∈ s.left) ∧
  (s.escL = false → u ∈ s.left ∨ v ∈ s.left)

private lemma k12_noRet_false (G : SimpleGraph V) (h u v : V) (huv : u ≠ v)
    (hadj_hu : G.Adj h u) (hadj_hv : G.Adj h v) :
    ∀ (s : State V) (q : List (Finset V)),
      K12NoRetInv h u v s → Solves G 1 s q → retSum s.escL q = 0 → False
  | s, [], hinv, hs, _ => by
      simp only [Solves] at hs
      rcases hinv with ⟨_, _, hR⟩
      have hor := hR hs.2
      rw [hs.1] at hor
      simp at hor
  | s, S :: q, hinv, hs, hret => by
      simp only [Solves] at hs
      rcases hs with ⟨⟨hsub, hcard, hsafe⟩, hs_next⟩
      rcases hinv with ⟨hh, hL, hR⟩
      cases he : s.escL
      · rw [he] at hret
        simp only [retSum, Nat.add_eq_zero_iff, Finset.card_eq_zero] at hret
        rcases hret with ⟨hret_next, rfl⟩
        have hsafeR : Safe G (univ \ s.left) := by
          simpa [State.here, he] using hsafe
        have hhR : h ∈ univ \ s.left := mem_sdiff.mpr ⟨mem_univ h, hh⟩
        have huL : u ∈ s.left := by
          by_contra hu
          exact hsafeR h hhR u (mem_sdiff.mpr ⟨mem_univ u, hu⟩) hadj_hu
        have hvL : v ∈ s.left := by
          by_contra hv
          exact hsafeR h hhR v (mem_sdiff.mpr ⟨mem_univ v, hv⟩) hadj_hv
        have hinv' : K12NoRetInv h u v (s.move ∅) := by
          simp only [K12NoRetInv, State.move, he, Bool.false_eq_true, ↓reduceIte, union_empty]
          exact ⟨hh, fun _ => ⟨huL, hvL⟩, by simp⟩
        have hret' : retSum (s.move ∅).escL q = 0 := by
          rw [State.move_escL, he]
          exact hret_next
        exact k12_noRet_false G h u v huv hadj_hu hadj_hv (s.move ∅) q hinv' hs_next hret'
      · rw [he] at hret
        simp only [retSum] at hret
        obtain ⟨huL, hvL⟩ := hL he
        have huv_sdiff : u ∈ s.left \ S ∨ v ∈ s.left \ S := by
          by_contra hnot
          push Not at hnot
          have huS : u ∈ S := by
            by_contra huS
            exact hnot.1 (mem_sdiff.mpr ⟨huL, huS⟩)
          have hvS : v ∈ S := by
            by_contra hvS
            exact hnot.2 (mem_sdiff.mpr ⟨hvL, hvS⟩)
          have hpair : ({u, v} : Finset V) ⊆ S := by
            intro z hz
            simp only [mem_insert, mem_singleton] at hz
            rcases hz with rfl | rfl <;> assumption
          have := (Finset.card_le_card hpair).trans hcard
          rw [Finset.card_pair huv] at this
          omega
        have hinv' : K12NoRetInv h u v (s.move S) := by
          simp only [K12NoRetInv, State.move, he, ↓reduceIte]
          exact ⟨fun hm => hh (mem_sdiff.mp hm).1, by simp, fun _ => huv_sdiff⟩
        have hret' : retSum (s.move S).escL q = 0 := by
          rw [State.move_escL, he]
          exact hret
        exact k12_noRet_false G h u v huv hadj_hu hadj_hv (s.move S) q hinv' hs_next hret'

/-- `K_{1,2}` with `n - 3` isolated vertices (`n ≥ 3`) at `C = 1` has `L_min = 2 * n + 1`. -/
theorem k12_lmin (G : SimpleGraph V) (h u v : V)
    (hhu : h ≠ u) (hhv : h ≠ v) (huv : u ≠ v)
    (hadj : ∀ a b, G.Adj a b ↔ (a = h ∧ (b = u ∨ b = v)) ∨ ((a = u ∨ a = v) ∧ b = h)) :
    IsLmin G 1 (2 * Fintype.card V + 1) := by
  have hadj_hu : G.Adj h u := (hadj h u).mpr (Or.inl ⟨rfl, Or.inl rfl⟩)
  have hadj_hv : G.Adj h v := (hadj h v).mpr (Or.inl ⟨rfl, Or.inr rfl⟩)
  have hsafe_no_h : ∀ {A : Finset V}, h ∉ A → Safe G A := by
    intro A hhA a ha b hb hab
    rw [hadj] at hab
    rcases hab with ⟨rfl, _⟩ | ⟨_, rfl⟩
    · exact hhA ha
    · exact hhA hb
  have hsafe_single : ∀ x : V, Safe G {x} := by
    intro x a ha b hb hab
    rw [mem_singleton] at ha hb
    rw [ha, hb] at hab
    exact G.loopless.irrefl x hab
  have hn3 : 3 ≤ Fintype.card V := by
    have hcard3 : ({h, u, v} : Finset V).card = 3 := by
      rw [Finset.card_insert_of_notMem, Finset.card_pair huv]
      simp [hhu, hhv]
    rw [← hcard3]
    exact Finset.card_le_univ _
  constructor
  · let iso : List V := (univ \ ({h, u, v} : Finset V)).toList
    let tail : List (Finset V) := [{u}, {h}, {v}, ∅, {h}]
    let p : List (Finset V) := {h} :: ∅ :: (isoSchedule iso ++ tail)
    have htail_solves : Solves G 1 ⟨{u, v}, true⟩ tail := by
      simp only [tail, Solves, Legal, State.here, State.move, Bool.false_eq_true, ↓reduceIte]
      have hs1_sub : ({u} : Finset V) ⊆ {u, v} := by simp
      have hs1_safe : Safe G ({u, v} \ {u}) := by
        have : ({u, v} : Finset V) \ {u} = {v} := by
          ext z; by_cases hzu : z = u <;> simp [hzu, huv]
        rw [this]
        exact hsafe_single v
      have hs2_sub : ({h} : Finset V) ⊆ univ \ ({u, v} \ {u}) := by
        intro z hz
        simp only [mem_singleton] at hz
        subst hz
        simp [hhu, hhv]
      have hs2_safe : Safe G ((univ \ ({u, v} \ {u})) \ {h}) :=
        hsafe_no_h (by simp)
      have hs3_sub : ({v} : Finset V) ⊆ ({u, v} \ {u}) ∪ {h} := by
        intro z hz
        simp only [mem_singleton] at hz
        subst hz
        simp [huv.symm]
      have hs3_safe : Safe G ((({u, v} \ {u}) ∪ {h}) \ {v}) := by
        have : (({u, v} : Finset V) \ {u} ∪ {h}) \ {v} = {h} := by
          ext z
          by_cases hzh : z = h <;> by_cases hzu : z = u <;> by_cases hzv : z = v <;>
            simp [hzh, hzu, hzv, hhu, hhv, huv, hhu.symm, hhv.symm, huv.symm]
        rw [this]
        exact hsafe_single h
      have hs4_safe : Safe G ((univ \ ((({u, v} \ {u}) ∪ {h}) \ {v})) \ ∅) := by
        apply hsafe_no_h
        simp [hhv]
      have hs5_sub : ({h} : Finset V) ⊆ ((({u, v} \ {u}) ∪ {h}) \ {v}) ∪ ∅ := by
        intro z hz
        simp only [mem_singleton] at hz
        subst hz
        simp [hhv]
      have hs5_safe : Safe G (((({u, v} \ {u}) ∪ {h}) \ {v} ∪ ∅) \ {h}) :=
        hsafe_no_h (by simp)
      have hfin : ((((({u, v} : Finset V) \ {u} ∪ {h}) \ {v}) ∪ ∅) \ {h}) = ∅ := by
        ext z
        by_cases hzh : z = h <;> by_cases hzu : z = u <;> by_cases hzv : z = v <;>
          simp [hzh, hzu, hzv, hhu, hhv, huv, hhu.symm, hhv.symm, huv.symm]
      refine ⟨⟨hs1_sub, by simp, hs1_safe⟩,
        ⟨hs2_sub, by simp, hs2_safe⟩,
        ⟨hs3_sub, by simp, hs3_safe⟩,
        ⟨Finset.empty_subset _, by simp, hs4_safe⟩,
        ⟨hs5_sub, by simp, hs5_safe⟩,
        hfin, trivial⟩
    have hiso_sdiff : (univ \ {h} : Finset V) \ iso.toFinset = {u, v} := by
      ext z
      by_cases hzh : z = h <;> by_cases hzu : z = u <;> by_cases hzv : z = v <;>
        simp [iso, hzh, hzu, hzv, hhu, hhv, hhu.symm, hhv.symm]
    have hmid_solves : Solves G 1 ⟨univ \ {h}, true⟩ (isoSchedule iso ++ tail) := by
      apply k12_isoSchedule_solves G h u v hadj tail iso (univ \ {h}) (Finset.nodup_toList _)
        (by simp) (by simp [hhu.symm]) (by simp [hhv.symm])
      · intro w hw
        simp only [iso, Finset.mem_toList, mem_sdiff, mem_univ, true_and, mem_insert,
          mem_singleton, not_or] at hw ⊢
        exact hw.1
      · intro w hw
        simp only [iso, Finset.mem_toList, mem_sdiff, mem_univ, true_and, mem_insert,
          mem_singleton, not_or] at hw
        exact hw
      · rwa [hiso_sdiff]
    have hplan : Plan G 1 p := by
      simp only [p, Plan, Solves, State.init, Legal, State.here, State.move,
        Bool.false_eq_true, ↓reduceIte, union_empty]
      have hleg1 : ({h} : Finset V) ⊆ univ ∧ ({h} : Finset V).card ≤ 1 ∧ Safe G (univ \ {h}) :=
        ⟨subset_univ _, by simp, hsafe_no_h (by simp)⟩
      have hleg2 : (∅ : Finset V) ⊆ univ \ (univ \ {h}) ∧ (∅ : Finset V).card ≤ 1 ∧
          Safe G ((univ \ (univ \ {h})) \ ∅) := by
        refine ⟨Finset.empty_subset _, by simp, ?_⟩
        have heq : (univ \ (univ \ {h}) : Finset V) \ ∅ = {h} := by
          ext z; simp
        rw [heq]
        exact hsafe_single h
      exact ⟨hleg1, hleg2, hmid_solves⟩
    have hlen : p.length = 2 * Fintype.card V + 1 := by
      have hiso_len : iso.length = Fintype.card V - 3 := by
        have hcard3 : ({h, u, v} : Finset V).card = 3 := by
          rw [Finset.card_insert_of_notMem, Finset.card_pair huv]
          simp [hhu, hhv]
        simp only [iso, Finset.length_toList,
          Finset.card_sdiff_of_subset (subset_univ ({h, u, v} : Finset V)),
          Finset.card_univ, hcard3]
      simp only [p, tail, List.length_cons, List.length_append, isoSchedule_length, hiso_len,
        List.length_nil]
      omega
    exact ⟨p, hplan, hlen⟩
  · intro p hp
    have hslack := plan_capacity_slack G 1 p hp
    have hlen := solves_fwdCount_rel G 1 State.init p hp
    simp only [State.init, ite_true, one_mul] at hslack hlen
    have hret_pos : 1 ≤ retSum true p := by
      by_contra hnot
      have hret0 : retSum true p = 0 := by omega
      cases p with
      | nil => simp [Plan, Solves, State.init] at hp
      | cons S₁ p' =>
          simp only [Plan, Solves] at hp
          rcases hp with ⟨⟨_, hS1c, hS1safe⟩, hp'⟩
          have hhS1 : h ∈ S₁ := by
            by_contra hhnot
            have huS1 : u ∈ S₁ := by
              by_contra hunot
              exact hS1safe h (mem_sdiff.mpr ⟨by simp [State.init, State.here], hhnot⟩)
                u (mem_sdiff.mpr ⟨by simp [State.init, State.here], hunot⟩) hadj_hu
            have hvS1 : v ∈ S₁ := by
              by_contra hvnot
              exact hS1safe h (mem_sdiff.mpr ⟨by simp [State.init, State.here], hhnot⟩)
                v (mem_sdiff.mpr ⟨by simp [State.init, State.here], hvnot⟩) hadj_hv
            have hpair : ({u, v} : Finset V) ⊆ S₁ := by
              intro z hz
              simp only [mem_insert, mem_singleton] at hz
              rcases hz with rfl | rfl <;> assumption
            have := (Finset.card_le_card hpair).trans hS1c
            rw [Finset.card_pair huv] at this
            omega
          have hS1_eq : S₁ = {h} := by
            have h1 : 1 ≤ S₁.card := Finset.card_pos.mpr ⟨h, hhS1⟩
            have hcard1 : S₁.card = 1 := by omega
            rcases Finset.card_eq_one.mp hcard1 with ⟨a, rfl⟩
            simp only [mem_singleton] at hhS1
            subst hhS1
            rfl
          subst hS1_eq
          have hmove1 : (State.init : State V).move {h} = ⟨univ \ {h}, false⟩ := by
            simp [State.init, State.move]
          rw [hmove1] at hp'
          have hinv1 : K12NoRetInv h u v ⟨univ \ {h}, false⟩ := by
            simp only [K12NoRetInv, mem_sdiff, mem_univ, mem_singleton, not_true_eq_false,
              and_false, not_false_eq_true, Bool.false_eq_true, false_implies, true_and,
              hhu.symm, hhv.symm, or_self]
            exact fun _ => trivial
          simp only [retSum] at hret0
          exact k12_noRet_false G h u v huv hadj_hu hadj_hv ⟨univ \ {h}, false⟩ p' hinv1 hp' hret0
    omega

/-! ## 2. Star `K_{1,k}` (`k ≥ 3`) Unsolvable at `C = 1` (§3.2, §7.4) -/

private def StarInv (G : SimpleGraph V) (h : V) (U : Finset V) (s : State V) : Prop :=
  (U \ s.left).card ≤ 1 ∧
  (s.escL = true → Safe G (univ \ s.left)) ∧
  (s.escL = true → h ∉ s.left → U ⊆ s.left) ∧
  (s.escL = false → h ∈ s.left → Disjoint U s.left)

private lemma starInv_init (G : SimpleGraph V) (h : V) (U : Finset V) :
    StarInv G h U (State.init : State V) := by
  refine ⟨?_, fun _ => ?_, fun _ hh => ?_, by simp [State.init]⟩
  · simp [State.init, Finset.sdiff_eq_empty_iff_subset.mpr (subset_univ U)]
  · simp [State.init]
    intro u hu; simp at hu
  · simp [State.init] at hh

private lemma starInv_step (G : SimpleGraph V) (h : V) (U : Finset V)
    (hU3 : U.card = 3) (hadj : ∀ u ∈ U, G.Adj h u)
    (s : State V) (S : Finset V) (hinv : StarInv G h U s) (hleg : Legal G 1 s S) :
    StarInv G h U (s.move S) := by
  rcases hinv with ⟨hUcard, _, hL, hR⟩
  rcases hleg with ⟨hsub, hcard, hsafe⟩
  cases he : s.escL
  · -- Return crossing: escL = false → true
    have hhere : s.here = univ \ s.left := by simp [State.here, he]
    have hmove : s.move S = ⟨s.left ∪ S, true⟩ := by simp [State.move, he]
    rw [hhere] at hsub hsafe
    rw [hmove]
    have hnotL : h ∉ s.left := by
      intro hh
      have hdisj := hR he hh
      have hsubU : U ⊆ U \ s.left := by
        intro u hu
        exact mem_sdiff.mpr ⟨hu, Finset.disjoint_left.mp hdisj hu⟩
      have := Finset.card_le_card hsubU
      omega
    have hRmem : h ∈ univ \ s.left := mem_sdiff.mpr ⟨mem_univ h, hnotL⟩
    have hsuf1 : (U \ (s.left ∪ S)).card ≤ 1 := by
      have : U \ (s.left ∪ S) ⊆ U \ s.left := by
        intro u hu
        simp only [mem_sdiff, mem_union, not_or] at hu ⊢
        exact ⟨hu.1, hu.2.1⟩
      exact (Finset.card_le_card this).trans hUcard
    refine ⟨hsuf1, fun _ => ?_, fun _ hh => ?_, by simp⟩
    · intro u hu v hv huv
      simp only [mem_sdiff, mem_univ, true_and, mem_union, not_or] at hu hv
      exact hsafe u (mem_sdiff.mpr ⟨mem_sdiff.mpr ⟨mem_univ u, hu.1⟩, hu.2⟩)
                  v (mem_sdiff.mpr ⟨mem_sdiff.mpr ⟨mem_univ v, hv.1⟩, hv.2⟩) huv
    · have hhS : h ∉ S := fun hs => hh (mem_union_right _ hs)
      have hleft_h : h ∈ (univ \ s.left) \ S := mem_sdiff.mpr ⟨hRmem, hhS⟩
      intro u hu
      by_contra hunot
      simp only [mem_union, not_or] at hunot
      have hu_left : u ∈ (univ \ s.left) \ S :=
        mem_sdiff.mpr ⟨mem_sdiff.mpr ⟨mem_univ u, hunot.1⟩, hunot.2⟩
      exact hsafe h hleft_h u hu_left (hadj u hu)
  · -- Forward crossing: escL = true → false
    have hhere : s.here = s.left := by simp [State.here, he]
    have hmove : s.move S = ⟨s.left \ S, false⟩ := by simp [State.move, he]
    rw [hhere] at hsub hsafe
    rw [hmove]
    by_cases hh : h ∈ s.left
    · have hhS : h ∈ S := by
        by_contra hnot
        have hhin : h ∈ s.left \ S := mem_sdiff.mpr ⟨hh, hnot⟩
        have hdisj : Disjoint U (s.left \ S) := by
          rw [Finset.disjoint_left]
          intro u hu hus
          exact hsafe h hhin u hus (hadj u hu)
        have hsub1 : U \ S ⊆ U \ s.left := by
          intro u hu
          simp only [mem_sdiff] at hu ⊢
          refine ⟨hu.1, fun hul => Finset.disjoint_left.mp hdisj hu.1 (mem_sdiff.mpr ⟨hul, hu.2⟩)⟩
        have hU_sub : U ⊆ (U \ S) ∪ S := by
          intro u hu
          by_cases huS : u ∈ S
          · exact mem_union_right _ huS
          · exact mem_union_left _ (mem_sdiff.mpr ⟨hu, huS⟩)
        have hU_sdiff : U.card ≤ (U \ S).card + S.card :=
          (Finset.card_le_card hU_sub).trans (Finset.card_union_le _ _)
        have : (U \ S).card ≤ 1 := (Finset.card_le_card hsub1).trans hUcard
        omega
      have hS_eq : S = {h} := by
        have h1 : 1 ≤ S.card := Finset.card_pos.mpr ⟨h, hhS⟩
        have heq1 : S.card = 1 := by omega
        rcases Finset.card_eq_one.mp heq1 with ⟨a, rfl⟩
        simp only [mem_singleton] at hhS
        subst hhS
        rfl
      have hhU : h ∉ U := fun hmem => (hadj h hmem).ne rfl
      have hU_eq : U \ (s.left \ S) = U \ s.left := by
        ext u
        simp only [mem_sdiff, hS_eq, mem_singleton]
        constructor
        · rintro ⟨hu, hnot⟩
          refine ⟨hu, fun hul => hnot ⟨hul, ?_⟩⟩
          rintro rfl
          exact hhU hu
        · rintro ⟨hu, hnot⟩
          exact ⟨hu, fun ⟨hul, _⟩ => hnot hul⟩
      have hnot_h : h ∉ s.left \ S := by simp [hS_eq]
      refine ⟨by rw [hU_eq]; exact hUcard, by simp, by simp, fun _ hhin => absurd hhin hnot_h⟩
    · have hUsub : U ⊆ s.left := hL he hh
      have hU_sdiff : U \ (s.left \ S) ⊆ S := by
        intro u hu
        simp only [mem_sdiff] at hu
        by_contra hnotS
        exact hu.2 ⟨hUsub hu.1, hnotS⟩
      have hcard_le : (U \ (s.left \ S)).card ≤ 1 :=
        (Finset.card_le_card hU_sdiff).trans hcard
      have hnot_h : h ∉ s.left \ S := fun hmem => hh (mem_sdiff.mp hmem).1
      refine ⟨hcard_le, by simp, by simp, fun _ hhin => absurd hhin hnot_h⟩

private lemma starInv_solves (G : SimpleGraph V) (h : V) (U : Finset V)
    (hU3 : U.card = 3) (hadj : ∀ u ∈ U, G.Adj h u) :
    ∀ (s : State V) (p : List (Finset V)),
      StarInv G h U s → Solves G 1 s p → False
  | s, [], hinv, hs => by
      simp only [Solves] at hs
      have h1 := hinv.1
      rw [hs.1, Finset.sdiff_empty, hU3] at h1
      omega
  | s, S :: p, hinv, hs => by
      simp only [Solves] at hs
      exact starInv_solves G h U hU3 hadj (s.move S) p
        (starInv_step G h U hU3 hadj s S hinv hs.1) hs.2

/-- Any graph containing a vertex of degree at least 3 (`K_{1,k}` for `k ≥ 3`)
is unsolvable at capacity `C = 1`. -/
theorem star_unsolvable_cap_one (G : SimpleGraph V) (h u₁ u₂ u₃ : V)
    (h12 : u₁ ≠ u₂) (h13 : u₁ ≠ u₃) (h23 : u₂ ≠ u₃)
    (e1 : G.Adj h u₁) (e2 : G.Adj h u₂) (e3 : G.Adj h u₃) :
    ¬ Solvable G 1 := by
  rintro ⟨p, hp⟩
  let U : Finset V := {u₁, u₂, u₃}
  have hU3 : U.card = 3 := by
    rw [Finset.card_insert_of_notMem, Finset.card_pair h23]
    simp [h12, h13]
  have hadj : ∀ u ∈ U, G.Adj h u := by
    intro u hu
    simp only [U, mem_insert, mem_singleton] at hu
    rcases hu with rfl | rfl | rfl <;> assumption
  exact starInv_solves G h U hU3 hadj State.init p (starInv_init G h U) hp

/-! ## 3. Repaired Split Characterisation Q1 (§3.1) -/

/-- `CanSplit G C` always yields a valid 3-crossing plan. -/
theorem plan_three_of_canSplit (G : SimpleGraph V) (C : ℕ) (hs : CanSplit G C) :
    ∃ p, Plan G C p ∧ p.length = 3 := by
  rcases hs with ⟨A, hAcard, hBcard, hAsafe, hBsafe⟩
  refine ⟨[A, ∅, univ \ A], ?_, by simp⟩
  simp only [Plan, Solves, State.init, Legal, State.here, State.move,
    Bool.false_eq_true, ↓reduceIte, union_empty, sdiff_self]
  refine ⟨⟨subset_univ A, hAcard, hBsafe⟩, ?_⟩
  refine ⟨⟨Finset.empty_subset _, Nat.zero_le _, by simpa using hAsafe⟩, ?_⟩
  refine ⟨⟨subset_refl _, hBcard, fun u hu => by simp at hu⟩, rfl, trivial⟩

/-- If `C < Fintype.card V`, then `CanSplit G C` implies `IsLmin G C 3`. -/
theorem lmin_three_of_canSplit (G : SimpleGraph V) (C : ℕ)
    (hCn : C < Fintype.card V) (hs : CanSplit G C) : IsLmin G C 3 := by
  refine ⟨plan_three_of_canSplit G C hs, fun p hp => ?_⟩
  have hodd := plan_length_odd G C p hp
  cases p with
  | nil => simp [Plan, Solves, State.init] at hp
  | cons S p' =>
      cases p' with
      | nil =>
          simp only [Plan, Solves, State.init, Legal, State.here, State.move, ite_true] at hp
          have hsub : univ ⊆ S := by
            intro x _
            by_contra hx
            have := Finset.eq_empty_iff_forall_notMem.mp hp.2.1 x
            simp [hx] at this
          have hcard := (Finset.card_le_card hsub).trans hp.1.2.1
          simp only [Finset.card_univ] at hcard
          omega
      | cons _ p'' =>
          cases p'' with
          | nil => simp [List.length_cons] at hodd
          | cons _ _ => simp [List.length_cons]

/-- Repaired reverse direction of Q1: whenever `2 * C ≤ n` (which holds automatically at
`C = τ(G)` for bipartite `G`), any 3-crossing plan forces `C₀ = ∅` and hence `CanSplit G C`. -/
theorem canSplit_of_plan_three_of_two_mul_le (G : SimpleGraph V) (C : ℕ)
    (h2C : 2 * C ≤ Fintype.card V) (hp : ∃ p, Plan G C p ∧ p.length = 3) :
    CanSplit G C := by
  rcases hp with ⟨p, hplan, hlen⟩
  rcases p with _ | ⟨S₁, _ | ⟨R₁, _ | ⟨S₂, _ | _⟩⟩⟩ <;> simp at hlen
  simp only [Plan, Solves, State.init, Legal, State.here, State.move,
    Bool.false_eq_true, ↓reduceIte] at hplan
  rcases hplan with ⟨⟨_, hS1c, hS1safe⟩, ⟨hR1sub, hR1c, hR1safe⟩, ⟨_, hS2c, _⟩, hfin, _⟩
  have hdisj : Disjoint (univ \ S₁) R₁ := by
    rw [Finset.disjoint_left]
    intro x hx hxR
    have := hR1sub hxR
    simp at hx this
    exact hx this
  have hsub2 : (univ \ S₁) ∪ R₁ ⊆ S₂ := by
    intro x hx
    by_contra hnot
    have := Finset.eq_empty_iff_forall_notMem.mp hfin x
    simp [hx, hnot] at this
  have hcard_union : (univ \ S₁).card + R₁.card ≤ C := by
    rw [← Finset.card_union_of_disjoint hdisj]
    exact (Finset.card_le_card hsub2).trans hS2c
  have hdiff : (univ \ S₁).card = Fintype.card V - S₁.card := by
    rw [Finset.card_sdiff_of_subset (subset_univ _), Finset.card_univ]
  have hR1_zero : R₁ = ∅ := by
    rw [Finset.card_eq_zero.symm]
    omega
  subst hR1_zero
  simp only [Finset.sdiff_empty, Finset.card_empty, add_zero] at hR1safe hcard_union
  refine ⟨S₁, hS1c, hcard_union, ?_, hS1safe⟩
  simpa using hR1safe

/-- Repaired Split Characterisation Theorem (Q1, §3.1): for any bipartite predation
graph `G` with `C = τ(G) ≥ 1`, `L_min = 3 ↔ CanSplit G C`. -/
theorem bipartite_lmin_three_iff_canSplit (G : SimpleGraph V) (C : ℕ)
    (hbip : Bipartite G) (htau : IsTau G C) (hC : 1 ≤ C) :
    IsLmin G C 3 ↔ CanSplit G C := by
  have h2C : 2 * C ≤ Fintype.card V := bipartite_two_tau_le_card G C hbip htau
  constructor
  · intro hL
    exact canSplit_of_plan_three_of_two_mul_le G C h2C hL.1
  · intro hs
    exact lmin_three_of_canSplit G C (by omega) hs

/-! ## 4. Explicit Counterexamples to Unqualified Claims in §3.1 & §7.3A -/

/-- Star graph on `Fin 5` with hub `0` (`K_{1,4}`). -/
def k14Graph : SimpleGraph (Fin 5) where
  Adj a b := (a = 0 ∧ b ≠ 0) ∨ (b = 0 ∧ a ≠ 0)
  symm := ⟨by intro a b h; tauto⟩
  loopless := ⟨by intro a h; rcases h with ⟨rfl, hne⟩ | ⟨rfl, hne⟩ <;> exact hne rfl⟩

instance : DecidableRel k14Graph.Adj := fun a b => by
  dsimp [k14Graph]; infer_instance

/-- `K_{1,4}` at `C = 3` (`n = 5 > C`, `τ = 1`) has `L_min = 3` yet `¬ CanSplit k14Graph 3`:
showing `C = τ` (or `2C ≤ n`) is essential in Q1. -/
theorem split_counterexample_k14 :
    IsLmin k14Graph 3 3 ∧ ¬ CanSplit k14Graph 3 := by
  have hplan3 : Plan k14Graph 3 [{0, 1, 2}, {0}, {0, 3, 4}] := by
    unfold Plan; decide
  have hLmin : IsLmin k14Graph 3 3 := by
    refine ⟨⟨[{0, 1, 2}, {0}, {0, 3, 4}], hplan3, by simp⟩, fun p hp => ?_⟩
    have hodd := plan_length_odd k14Graph 3 p hp
    cases p with
    | nil => simp [Plan, Solves, State.init] at hp
    | cons S p' =>
        cases p' with
        | nil =>
            simp only [Plan, Solves, State.init, Legal, State.here, State.move, ite_true] at hp
            have hsub : univ ⊆ S := by
              intro x _
              by_contra hx
              have := Finset.eq_empty_iff_forall_notMem.mp hp.2.1 x
              simp [hx] at this
            have hcard := (Finset.card_le_card hsub).trans hp.1.2.1
            simp at hcard
        | cons _ p'' =>
            cases p'' with
            | nil => simp at hodd
            | cons _ _ => simp
  refine ⟨hLmin, ?_⟩
  decide

/-- Path `P_3` on `Fin 3` (`0 - 1 - 2`). -/
def p3Graph : SimpleGraph (Fin 3) where
  Adj a b := (a = 0 ∧ b = 1) ∨ (a = 1 ∧ b = 0) ∨ (a = 1 ∧ b = 2) ∨ (a = 2 ∧ b = 1)
  symm := ⟨by intro a b h; tauto⟩
  loopless := ⟨by intro a h; rcases h with ⟨rfl, h⟩ | ⟨rfl, h⟩ | ⟨rfl, h⟩ | ⟨rfl, h⟩ <;> exact absurd h (by decide)⟩

instance : DecidableRel p3Graph.Adj := fun a b => by
  dsimp [p3Graph]; infer_instance

/-- Counterexample to §3.1's prerequisite lemma claim ("any 3-crossing backtracking
plan has an equivalent non-backtracking variant"): on `P_3` at `C = 2`, `[{0,1}, {0}, {0,2}]`
is valid, yet dropping `C₀ = {0}` to `[{0,1}, ∅, {2}]` is INVALID. -/
theorem split_lemma_counterexample_p3 :
    Plan p3Graph 2 [{0, 1}, {0}, {0, 2}] ∧ ¬ Plan p3Graph 2 [{0, 1}, ∅, {2}] := by
  unfold Plan; decide

/-- Counterexample to §7.3A's Dual Scan assumption: two `K_{1,2}` paths (`0-1-2`, `3-4-5`)
joined by `1-4` on `Fin 6` is bipartite with `τ = 2`, yet `{1, 4}` is the UNIQUE minimum
vertex cover and crosses the bipartition, so NO bipartition side contains a minimum VC. -/
def dualScanBadGraph : SimpleGraph (Fin 6) where
  Adj a b :=
    (a = 0 ∧ b = 1) ∨ (a = 1 ∧ b = 0) ∨
    (a = 1 ∧ b = 2) ∨ (a = 2 ∧ b = 1) ∨
    (a = 3 ∧ b = 4) ∨ (a = 4 ∧ b = 3) ∨
    (a = 4 ∧ b = 5) ∨ (a = 5 ∧ b = 4) ∨
    (a = 1 ∧ b = 4) ∨ (a = 4 ∧ b = 1)
  symm := ⟨by intro a b h; tauto⟩
  loopless := ⟨by
    intro a h
    rcases h with ⟨rfl, h⟩ | ⟨rfl, h⟩ | ⟨rfl, h⟩ | ⟨rfl, h⟩ | ⟨rfl, h⟩ |
      ⟨rfl, h⟩ | ⟨rfl, h⟩ | ⟨rfl, h⟩ | ⟨rfl, h⟩ | ⟨rfl, h⟩ <;> exact absurd h (by decide)⟩

instance : DecidableRel dualScanBadGraph.Adj := fun a b => by
  dsimp [dualScanBadGraph]; infer_instance

instance (G : SimpleGraph V) [DecidableRel G.Adj] (K : Finset V) : Decidable (IsVC G K) := by
  unfold IsVC; infer_instance

instance (G : SimpleGraph V) [DecidableRel G.Adj] (C : ℕ) : Decidable (LeTau G C) := by
  unfold LeTau; infer_instance

theorem dual_scan_counterexample :
    Bipartite dualScanBadGraph ∧
    IsTau dualScanBadGraph 2 ∧
    ∀ A : Finset (Fin 6), Safe dualScanBadGraph A → Safe dualScanBadGraph (univ \ A) →
      (∀ K ⊆ A, K.card = 2 → ¬ IsVC dualScanBadGraph K) ∧
      (∀ K ⊆ univ \ A, K.card = 2 → ¬ IsVC dualScanBadGraph K) := by
  refine ⟨⟨{0, 2, 4}, by decide, by decide⟩, ⟨⟨{1, 4}, by decide, by decide⟩, ?_⟩, ?_⟩
  · decide
  · decide

end PairExclusion
