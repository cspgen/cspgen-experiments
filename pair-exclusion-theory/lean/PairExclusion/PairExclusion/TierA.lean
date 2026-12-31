import PairExclusion.Basic

/-!
# Tier A: Universal Lemmas and Structural Counting Identities

Formal proofs of the universal lemmas from §2, §3.1, §4, and §7.3C of
`experiments/summary/pair_exclusion_bipartite.md`:

1. `solves_length_parity`, `plan_length_odd`, `lmin_odd`: Parity Lemma (§3.1).
2. `solvable_le_first_vc`, `unsolvable_of_lt_tau`: Capacity < τ unsolvability (§2).
3. `solves_length_eq_two_fwdCount`, `solves_fwdSum_eq`, `plan_capacity_slack`,
   `plan_capacity_floor`: Capacity Slack Lemma & Capacity Floor Lemma (§3.1, §4).
4. `edgeless_satellites`, `bipartite_two_tau_le_card`: Edgeless Satellites & `2τ ≤ n` (§3.1).
5. `venn_eight_vector_count`, `venn_partition_sum`: 8-vector Venn decomposition count `C(n+4, 7)` (§2).
6. `nu_pair_indicator`: Private matching indicator decomposition `ν_ij` (§7.3C).
-/

namespace PairExclusion

open Finset

variable {V : Type*} [Fintype V] [DecidableEq V]

/-! ## 1. Parity Lemma (§3.1) -/

omit [Fintype V] in
@[simp]
lemma State.move_escL (s : State V) (S : Finset V) :
    (s.move S).escL = !s.escL := by
  cases h : s.escL <;> simp [State.move, h]

/-- Any solving sequence starting from `s` has length with parity matching `s.escL`. -/
theorem solves_length_parity (G : SimpleGraph V) (C : ℕ) :
    ∀ (s : State V) (p : List (Finset V)),
      Solves G C s p → p.length % 2 = if s.escL then 1 else 0
  | s, [], h => by
      simp [Solves] at h
      simp [h.2]
  | s, S :: p, h => by
      simp only [Solves] at h
      have ih := solves_length_parity G C (s.move S) p h.2
      rw [State.move_escL] at ih
      cases h_esc : s.escL <;> simp_all [List.length_cons] <;> omega

/-- Every valid plan has odd length. -/
theorem plan_length_odd (G : SimpleGraph V) (C : ℕ) (p : List (Finset V))
    (hp : Plan G C p) : p.length % 2 = 1 := by
  simpa [State.init] using solves_length_parity G C State.init p hp

/-- `L_min` is always odd. -/
theorem lmin_odd (G : SimpleGraph V) (C L : ℕ) (hL : IsLmin G C L) : L % 2 = 1 := by
  rcases hL.1 with ⟨p, hp, rfl⟩
  exact plan_length_odd G C p hp

/-! ## 2. Capacity < τ Unsolvability (§2) -/

/-- Any solvable instance admits a vertex cover of size at most `C` (the first forward cargo). -/
theorem solvable_le_first_vc (G : SimpleGraph V) (C : ℕ)
    (h : Solvable G C) : ∃ K, IsVC G K ∧ K.card ≤ C := by
  rcases h with ⟨p, hp⟩
  cases p with
  | nil =>
      simp [Plan, Solves, State.init] at hp
  | cons S p' =>
      simp only [Plan, Solves] at hp
      rcases hp.1 with ⟨_, hcard, hsafe⟩
      refine ⟨S, ?_, hcard⟩
      intro u v huv
      by_contra hnot
      push Not at hnot
      have hu : u ∈ State.init.here \ S := mem_sdiff.mpr ⟨by simp [State.init, State.here], hnot.1⟩
      have hv : v ∈ State.init.here \ S := mem_sdiff.mpr ⟨by simp [State.init, State.here], hnot.2⟩
      exact hsafe u hu v hv huv

/-- Any boat capacity strictly below `τ(G)` makes the puzzle unsolvable. -/
theorem unsolvable_of_lt_tau (G : SimpleGraph V) (C : ℕ)
    (ht : LeTau G (C + 1)) : ¬ Solvable G C := by
  intro hs
  rcases solvable_le_first_vc G C hs with ⟨K, hvc, hcard⟩
  have hle := ht K hvc
  omega

/-! ## 3. Capacity Floor & Capacity Slack (§3.1, §4) -/

lemma solves_fwdCount_rel (G : SimpleGraph V) (C : ℕ) :
    ∀ (s : State V) (p : List (Finset V)),
      Solves G C s p →
      2 * fwdCount s.escL p = p.length + (if s.escL then 1 else 0)
  | s, [], h => by
      simp [Solves] at h
      simp [h.2, fwdCount]
  | s, S :: p, h => by
      simp only [Solves] at h
      have ih := solves_fwdCount_rel G C (s.move S) p h.2
      rw [State.move_escL] at ih
      cases he : s.escL <;> (simp_all [fwdCount, List.length_cons]; try omega)

lemma solves_fwdCount_pos (G : SimpleGraph V) (C : ℕ) (s : State V) (p : List (Finset V))
    (hs : Solves G C s p) (he : s.escL = true) : 1 ≤ fwdCount true p := by
  have h := solves_fwdCount_rel G C s p hs
  rw [he] at h
  simp only [ite_true] at h
  omega

/-- Along any solving suffix from `s`, `fwdSum - retSum = s.left.card`. -/
theorem solves_fwdSum_eq (G : SimpleGraph V) (C : ℕ) :
    ∀ (s : State V) (p : List (Finset V)),
      Solves G C s p → fwdSum s.escL p = retSum s.escL p + s.left.card
  | s, [], h => by
      simp [Solves] at h
      simp [h.1, fwdSum, retSum]
  | s, S :: p, h => by
      simp only [Solves] at h
      have ih := solves_fwdSum_eq G C (s.move S) p h.2
      rw [State.move_escL] at ih
      rcases h.1 with ⟨hsub, _, _⟩
      cases he : s.escL
      · -- escL = false (return crossing): S ⊆ univ \ s.left, so disjoint from s.left
        have hdisj : Disjoint s.left S := by
          rw [Finset.disjoint_left]
          intro x hx hxs
          have := hsub hxs
          simp [State.here, he] at this
          exact this hx
        have hmove : (s.move S).left = s.left ∪ S := by simp [State.move, he]
        rw [he] at ih
        simp only [Bool.not_false, fwdSum, retSum] at ih ⊢
        rw [hmove, Finset.card_union_of_disjoint hdisj] at ih
        omega
      · -- escL = true (forward crossing): S ⊆ s.left
        have hsubL : S ⊆ s.left := by simpa [State.here, he] using hsub
        have hmove : (s.move S).left = s.left \ S := by simp [State.move, he]
        rw [he] at ih
        simp only [Bool.not_true, fwdSum, retSum] at ih ⊢
        rw [hmove, Finset.card_sdiff_of_subset hsubL] at ih
        have hle : S.card ≤ s.left.card := Finset.card_le_card hsubL
        omega

/-- Total forward cargo is bounded by `C * fwdCount`. -/
theorem solves_fwdSum_le (G : SimpleGraph V) (C : ℕ) :
    ∀ (s : State V) (p : List (Finset V)),
      Solves G C s p → fwdSum s.escL p ≤ C * fwdCount s.escL p
  | s, [], _ => by cases s.escL <;> simp [fwdSum, fwdCount]
  | s, S :: p, h => by
      simp only [Solves] at h
      have ih := solves_fwdSum_le G C (s.move S) p h.2
      rw [State.move_escL] at ih
      have hcard : S.card ≤ C := h.1.2.1
      cases he : s.escL <;> (simp_all [fwdSum, fwdCount, Nat.mul_add]; try omega)

/-- Capacity Slack Lemma (§3.1): `∑ |R_i| + n ≤ k * C`. -/
theorem plan_capacity_slack (G : SimpleGraph V) (C : ℕ) (p : List (Finset V))
    (hp : Plan G C p) :
    retSum true p + Fintype.card V ≤ C * fwdCount true p := by
  have heq := solves_fwdSum_eq G C State.init p hp
  have hle := solves_fwdSum_le G C State.init p hp
  simp only [State.init, Finset.card_univ] at heq hle
  omega

/-- Capacity Floor Lemma (§3.1): `2 * ⌈n / C⌉ - 1 ≤ p.length` for `1 ≤ C`. -/
theorem plan_capacity_floor (G : SimpleGraph V) (C : ℕ) (p : List (Finset V))
    (hp : Plan G C p) (hC : 1 ≤ C) :
    2 * ((Fintype.card V + C - 1) / C) - 1 ≤ p.length := by
  have hslack := plan_capacity_slack G C p hp
  have hnle : Fintype.card V ≤ C * fwdCount true p := by omega
  have hceil : (Fintype.card V + C - 1) / C ≤ fwdCount true p := by
    rw [Nat.div_le_iff_le_mul_add_pred hC]
    omega
  have hlen := solves_fwdCount_rel G C State.init p hp
  simp only [State.init, ite_true] at hlen
  omega

/-! ## 4. Edgeless Satellites & Bipartite `2τ ≤ n` (§3.1) -/

/-- Any vertex cover leaves an independent satellite set (Edgeless Satellites Lemma). -/
theorem edgeless_satellites (G : SimpleGraph V) (K : Finset V) (hvc : IsVC G K) :
    Safe G (univ \ K) := by
  intro u hu v hv huv
  simp only [mem_sdiff, mem_univ, true_and] at hu hv
  rcases hvc u v huv with h | h
  · exact hu h
  · exact hv h

/-- In a bipartite graph with vertex cover number `t`, `2 * t ≤ n` (each bipartition side is a cover). -/
theorem bipartite_two_tau_le_card (G : SimpleGraph V) (t : ℕ)
    (hbip : Bipartite G) (ht : IsTau G t) : 2 * t ≤ Fintype.card V := by
  rcases hbip with ⟨A, hA, hB⟩
  have hvcB : IsVC G (univ \ A) := by
    intro u v huv
    by_contra hnot
    push Not at hnot
    have hu : u ∈ A := by simpa using hnot.1
    have hv : v ∈ A := by simpa using hnot.2
    exact hA u hu v hv huv
  have hvcA : IsVC G A := by
    intro u v huv
    by_contra hnot
    push Not at hnot
    exact hB u (mem_sdiff.mpr ⟨mem_univ u, hnot.1⟩) v (mem_sdiff.mpr ⟨mem_univ v, hnot.2⟩) huv
  have htA : t ≤ A.card := ht.2 A hvcA
  have htB : t ≤ (univ \ A).card := ht.2 (univ \ A) hvcB
  have hle : A.card ≤ Fintype.card V := Finset.card_le_univ A
  have hsum : A.card + (univ \ A).card = Fintype.card V := by
    rw [Finset.card_sdiff_of_subset (Finset.subset_univ A), Finset.card_univ]
    omega
  omega

/-! ## 5. 8-vector Venn Decomposition Count (§2) -/

/-- The number of `(k+1)`-tuples of naturals summing to `m` is `C(m + k, k)`. -/
theorem tuple_sum_card : ∀ (k m : ℕ),
    ((Finset.univ : Finset (Fin (k + 1) → Fin (m + 1))).filter
      (fun v => ∑ i, (v i : ℕ) = m)).card = Nat.choose (m + k) k
  | 0, m => by
      have : ((Finset.univ : Finset (Fin 1 → Fin (m + 1))).filter
          (fun v => ∑ i, (v i : ℕ) = m)) = {fun _ => ⟨m, Nat.lt_succ_self m⟩} := by
        ext v
        simp only [mem_filter, mem_univ, true_and, mem_singleton, Fin.sum_univ_one]
        constructor
        · intro h
          ext i
          fin_cases i
          exact h
        · intro h
          subst h
          rfl
      rw [this, card_singleton, Nat.choose_zero_right]
  | k + 1, 0 => by
      have : ((Finset.univ : Finset (Fin (k + 2) → Fin 1)).filter
          (fun v => ∑ i, (v i : ℕ) = 0)) = {fun _ => 0} := by
        ext v
        simp only [mem_filter, mem_univ, true_and, mem_singleton]
        constructor
        · intro _
          ext i
          exact congrArg Fin.val (Fin.eq_zero (v i))
        · intro h
          subst h
          simp
      rw [this, card_singleton, Nat.zero_add, Nat.choose_self]
  | k + 1, m + 1 => by
      let S := (Finset.univ : Finset (Fin (k + 2) → Fin (m + 2))).filter
        (fun v => ∑ i, (v i : ℕ) = m + 1)
      let S0 := S.filter (fun v => (v (Fin.last (k + 1)) : ℕ) = 0)
      let S1 := S.filter (fun v => 0 < (v (Fin.last (k + 1)) : ℕ))
      have hpart : S = S0 ∪ S1 := by
        ext v
        simp only [S0, S1, S, mem_union, mem_filter, mem_univ, true_and]
        omega
      have hdisj : Disjoint S0 S1 := by
        rw [Finset.disjoint_left]
        intro v hv0 hv1
        simp only [S0, S1, mem_filter] at hv0 hv1
        omega
      have hcard0 : S0.card = Nat.choose (m + 1 + k) k := by
        have ih := tuple_sum_card k (m + 1)
        rw [← ih]
        refine Finset.card_bij
          (fun v _ i => v i.castSucc)
          (fun v hv => by
            simp only [S0, S, mem_filter, mem_univ, true_and] at hv ⊢
            rw [Fin.sum_univ_castSucc, hv.2, add_zero] at hv
            exact hv.1)
          (fun v1 hv1 v2 hv2 heq => by
            simp only [S0, S, mem_filter, mem_univ, true_and] at hv1 hv2
            ext i
            refine Fin.lastCases ?_ (fun j => ?_) i
            · exact hv1.2.trans hv2.2.symm
            · exact congrArg Fin.val (congrFun heq j))
          (fun w hw => by
            simp only [mem_filter, mem_univ, true_and] at hw
            refine ⟨Fin.snoc w ⟨0, Nat.zero_lt_succ _⟩, ?_, ?_⟩
            · simp only [S0, S, mem_filter, mem_univ, true_and]
              refine ⟨?_, by simp⟩
              rw [Fin.sum_univ_castSucc]
              simpa using hw
            · ext i; simp)
      have hcard1 : S1.card = Nat.choose (m + (k + 1)) (k + 1) := by
        have ih := tuple_sum_card (k + 1) m
        rw [← ih]
        refine Finset.card_bij
          (fun v hv i =>
            if h : i = Fin.last (k + 1) then
              ⟨(v i : ℕ) - 1, by
                have := (v i).isLt
                omega⟩
            else
              ⟨(v i : ℕ), by
                simp only [S1, S, mem_filter, mem_univ, true_and] at hv
                have hpos : 1 ≤ (v (Fin.last (k + 1)) : ℕ) := hv.2
                have hne : i ≠ Fin.last (k + 1) := h
                have hsum2 : (v i : ℕ) + (v (Fin.last (k + 1)) : ℕ) ≤ ∑ j, (v j : ℕ) := by
                  have hsub : {i, Fin.last (k + 1)} ⊆ (Finset.univ : Finset (Fin (k + 2))) :=
                    Finset.subset_univ _
                  calc (v i : ℕ) + (v (Fin.last (k + 1)) : ℕ)
                      = ∑ j ∈ ({i, Fin.last (k + 1)} : Finset (Fin (k + 2))), (v j : ℕ) := by
                          rw [Finset.sum_pair hne]
                    _ ≤ ∑ j, (v j : ℕ) :=
                          Finset.sum_le_sum_of_subset_of_nonneg hsub (fun _ _ _ => Nat.zero_le _)
                omega⟩)
          (fun v hv => by
            simp only [S1, S, mem_filter, mem_univ, true_and] at hv ⊢
            have hsum := hv.1
            have hpos := hv.2
            rw [Fin.sum_univ_castSucc] at hsum ⊢
            have hcast : ∀ j : Fin (k + 1), j.castSucc ≠ Fin.last (k + 1) :=
              fun j => (Fin.castSucc_lt_last j).ne
            simp only [apply_dite Fin.val, Fin.val_mk, ↓reduceDIte]
            have hsum_cast : (∑ i : Fin (k + 1),
                if h : i.castSucc = Fin.last (k + 1) then (v i.castSucc : ℕ) - 1 else (v i.castSucc : ℕ)) =
                ∑ i : Fin (k + 1), (v i.castSucc : ℕ) :=
              Finset.sum_congr rfl (fun x _ => by simp [hcast x])
            rw [hsum_cast]
            omega)
          (fun v1 hv1 v2 hv2 heq => by
            simp only [S1, S, mem_filter, mem_univ, true_and] at hv1 hv2
            ext i
            by_cases hi : i = Fin.last (k + 1)
            · have hval := congrArg Fin.val (congrFun heq i)
              simp only [hi, ↓reduceDIte] at hval
              subst hi
              have h1 := hv1.2; have h2 := hv2.2
              omega
            · have hval := congrArg Fin.val (congrFun heq i)
              simp only [hi, ↓reduceDIte] at hval
              exact hval)
          (fun w hw => by
            simp only [mem_filter, mem_univ, true_and] at hw
            refine ⟨fun i =>
              if h : i = Fin.last (k + 1) then
                ⟨(w i : ℕ) + 1, by have := (w i).isLt; omega⟩
              else
                ⟨(w i : ℕ), by have := (w i).isLt; omega⟩, ?_, ?_⟩
            · simp only [S1, S, mem_filter, mem_univ, true_and]
              have hcast : ∀ j : Fin (k + 1), j.castSucc ≠ Fin.last (k + 1) :=
                fun j => (Fin.castSucc_lt_last j).ne
              refine ⟨?_, by simp⟩
              rw [Fin.sum_univ_castSucc]
              rw [Fin.sum_univ_castSucc] at hw
              simp only [apply_dite Fin.val, Fin.val_mk, ↓reduceDIte]
              have hsum_cast : (∑ i : Fin (k + 1),
                  if h : i.castSucc = Fin.last (k + 1) then (w i.castSucc : ℕ) + 1 else (w i.castSucc : ℕ)) =
                  ∑ i : Fin (k + 1), (w i.castSucc : ℕ) :=
                Finset.sum_congr rfl (fun x _ => by simp [hcast x])
              rw [hsum_cast]
              omega
            · ext i
              by_cases hi : i = Fin.last (k + 1) <;> simp [hi])
      change S.card = Nat.choose (m + 1 + (k + 1)) (k + 1)
      rw [hpart, Finset.card_union_of_disjoint hdisj, hcard0, hcard1]
      have hrec : Nat.choose (m + 1 + k) k + Nat.choose (m + (k + 1)) (k + 1) =
          Nat.choose (m + 1 + (k + 1)) (k + 1) := by
        have h1 : m + 1 + (k + 1) = (m + (k + 1)) + 1 := by omega
        have h2 : m + 1 + k = m + (k + 1) := by omega
        rw [h1, h2, Nat.choose_succ_succ, add_comm]
      exact hrec

/-- The number of 8-vectors of naturals summing to `n - 3` (for `3 ≤ n`) is `C(n + 4, 7)`. -/
theorem venn_eight_vector_count (n : ℕ) (hn : 3 ≤ n) :
    ((Finset.univ : Finset (Fin 8 → Fin (n - 2))).filter
      (fun v => ∑ i, (v i : ℕ) = n - 3)).card = Nat.choose (n + 4) 7 := by
  have h := tuple_sum_card 7 (n - 3)
  have heq : n - 3 + 1 = n - 2 := by omega
  have heq2 : n - 3 + 7 = n + 4 := by omega
  rw [heq, heq2] at h
  exact h

/-- Any 3 distinct hubs partition the remaining `n - 3` satellites into 8 disjoint Venn zones. -/
theorem venn_partition_sum (G : SimpleGraph V) [DecidableRel G.Adj] (h1 h2 h3 : V)
    (h12 : h1 ≠ h2) (h13 : h1 ≠ h3) (h23 : h2 ≠ h3) :
    let sat := univ \ ({h1, h2, h3} : Finset V)
    let k3  := (sat.filter (fun v => G.Adj h1 v ∧ G.Adj h2 v ∧ G.Adj h3 v)).card
    let s12 := (sat.filter (fun v => G.Adj h1 v ∧ G.Adj h2 v ∧ ¬ G.Adj h3 v)).card
    let s23 := (sat.filter (fun v => ¬ G.Adj h1 v ∧ G.Adj h2 v ∧ G.Adj h3 v)).card
    let s13 := (sat.filter (fun v => G.Adj h1 v ∧ ¬ G.Adj h2 v ∧ G.Adj h3 v)).card
    let p1  := (sat.filter (fun v => G.Adj h1 v ∧ ¬ G.Adj h2 v ∧ ¬ G.Adj h3 v)).card
    let p2  := (sat.filter (fun v => ¬ G.Adj h1 v ∧ G.Adj h2 v ∧ ¬ G.Adj h3 v)).card
    let p3  := (sat.filter (fun v => ¬ G.Adj h1 v ∧ ¬ G.Adj h2 v ∧ G.Adj h3 v)).card
    let iso := (sat.filter (fun v => ¬ G.Adj h1 v ∧ ¬ G.Adj h2 v ∧ ¬ G.Adj h3 v)).card
    k3 + s12 + s23 + s13 + p1 + p2 + p3 + iso = Fintype.card V - 3 := by
  intro sat k3 s12 s23 s13 p1 p2 p3 iso
  have hsat : sat.card = Fintype.card V - 3 := by
    have hcore : ({h1, h2, h3} : Finset V).card = 3 := by
      rw [card_insert_of_notMem, card_pair h23]
      simp [h12, h13]
    rw [card_sdiff_of_subset (subset_univ _), card_univ, hcore]
  rw [← hsat]
  have hsum : ∑ _v ∈ sat, 1 = sat.card := by simp
  rw [← hsum]
  have hind : ∀ v ∈ sat,
      (if G.Adj h1 v ∧ G.Adj h2 v ∧ G.Adj h3 v then 1 else 0) +
      (if G.Adj h1 v ∧ G.Adj h2 v ∧ ¬ G.Adj h3 v then 1 else 0) +
      (if ¬ G.Adj h1 v ∧ G.Adj h2 v ∧ G.Adj h3 v then 1 else 0) +
      (if G.Adj h1 v ∧ ¬ G.Adj h2 v ∧ G.Adj h3 v then 1 else 0) +
      (if G.Adj h1 v ∧ ¬ G.Adj h2 v ∧ ¬ G.Adj h3 v then 1 else 0) +
      (if ¬ G.Adj h1 v ∧ G.Adj h2 v ∧ ¬ G.Adj h3 v then 1 else 0) +
      (if ¬ G.Adj h1 v ∧ ¬ G.Adj h2 v ∧ G.Adj h3 v then 1 else 0) +
      (if ¬ G.Adj h1 v ∧ ¬ G.Adj h2 v ∧ ¬ G.Adj h3 v then 1 else 0) = 1 := by
    intro v _
    by_cases a1 : G.Adj h1 v <;> by_cases a2 : G.Adj h2 v <;> by_cases a3 : G.Adj h3 v <;>
      simp [a1, a2, a3]
  have hcongr : ∑ _v ∈ sat, 1 = ∑ v ∈ sat,
      ((if G.Adj h1 v ∧ G.Adj h2 v ∧ G.Adj h3 v then 1 else 0) +
       (if G.Adj h1 v ∧ G.Adj h2 v ∧ ¬ G.Adj h3 v then 1 else 0) +
       (if ¬ G.Adj h1 v ∧ G.Adj h2 v ∧ G.Adj h3 v then 1 else 0) +
       (if G.Adj h1 v ∧ ¬ G.Adj h2 v ∧ G.Adj h3 v then 1 else 0) +
       (if G.Adj h1 v ∧ ¬ G.Adj h2 v ∧ ¬ G.Adj h3 v then 1 else 0) +
       (if ¬ G.Adj h1 v ∧ G.Adj h2 v ∧ ¬ G.Adj h3 v then 1 else 0) +
       (if ¬ G.Adj h1 v ∧ ¬ G.Adj h2 v ∧ G.Adj h3 v then 1 else 0) +
       (if ¬ G.Adj h1 v ∧ ¬ G.Adj h2 v ∧ ¬ G.Adj h3 v then 1 else 0)) :=
    Finset.sum_congr rfl (fun v hv => (hind v hv).symm)
  rw [hcongr]
  simp only [k3, s12, s23, s13, p1, p2, p3, iso, Finset.card_filter, Finset.sum_add_distrib]

/-! ## 6. Private Matching Indicator Formula `ν_ij` (§7.3C) -/

/-- A matching between hubs `{h1, h2}` and disjoint private neighbor sets `P1, P2`
has maximum cardinality `(if P1.Nonempty then 1 else 0) + (if P2.Nonempty then 1 else 0)`. -/
def IsPrivatePairMatching (h1 h2 : V) (P1 P2 : Finset V) (M : Finset (V × V)) : Prop :=
  (∀ e ∈ M, (e.1 = h1 ∧ e.2 ∈ P1) ∨ (e.1 = h2 ∧ e.2 ∈ P2)) ∧
  (∀ e1 ∈ M, ∀ e2 ∈ M, e1 ≠ e2 → e1.1 ≠ e2.1 ∧ e1.2 ≠ e2.2)

omit [Fintype V] in
theorem nu_pair_indicator (h1 h2 : V) (hne : h1 ≠ h2) (P1 P2 : Finset V)
    (hdisj : Disjoint P1 P2) :
    (∀ M, IsPrivatePairMatching h1 h2 P1 P2 M →
      M.card ≤ (if P1.Nonempty then 1 else 0) + (if P2.Nonempty then 1 else 0)) ∧
    (∃ M, IsPrivatePairMatching h1 h2 P1 P2 M ∧
      M.card = (if P1.Nonempty then 1 else 0) + (if P2.Nonempty then 1 else 0)) := by
  constructor
  · intro M ⟨hedges, hmatch⟩
    have hsub1 : (M.filter (fun e => e.1 = h1)).card ≤ if P1.Nonempty then 1 else 0 := by
      by_cases hp1 : P1.Nonempty
      · simp only [hp1, ↓reduceIte]
        rw [Finset.card_le_one]
        intro a ha b hb
        simp only [mem_filter] at ha hb
        by_contra hab
        exact (hmatch a ha.1 b hb.1 hab).1 (ha.2.trans hb.2.symm)
      · simp only [hp1, ↓reduceIte, Nat.le_zero, Finset.card_eq_zero, Finset.filter_eq_empty_iff]
        intro e he h1eq
        rcases hedges e he with ⟨_, hmem⟩ | ⟨h2eq, _⟩
        · exact hp1 ⟨e.2, hmem⟩
        · exact hne (h1eq.symm.trans h2eq)
    have hsub2 : (M.filter (fun e => e.1 = h2)).card ≤ if P2.Nonempty then 1 else 0 := by
      by_cases hp2 : P2.Nonempty
      · simp only [hp2, ↓reduceIte]
        rw [Finset.card_le_one]
        intro a ha b hb
        simp only [mem_filter] at ha hb
        by_contra hab
        exact (hmatch a ha.1 b hb.1 hab).1 (ha.2.trans hb.2.symm)
      · simp only [hp2, ↓reduceIte, Nat.le_zero, Finset.card_eq_zero, Finset.filter_eq_empty_iff]
        intro e he h2eq
        rcases hedges e he with ⟨h1eq, _⟩ | ⟨_, hmem⟩
        · exact hne (h1eq.symm.trans h2eq)
        · exact hp2 ⟨e.2, hmem⟩
    have hsplit : M = M.filter (fun e => e.1 = h1) ∪ M.filter (fun e => e.1 = h2) := by
      ext e
      simp only [mem_union, mem_filter]
      constructor
      · intro he
        rcases hedges e he with ⟨h1eq, _⟩ | ⟨h2eq, _⟩
        · exact Or.inl ⟨he, h1eq⟩
        · exact Or.inr ⟨he, h2eq⟩
      · rintro (⟨he, _⟩ | ⟨he, _⟩) <;> exact he
    have hdisjM : Disjoint (M.filter (fun e => e.1 = h1)) (M.filter (fun e => e.1 = h2)) := by
      rw [Finset.disjoint_left]
      intro e h1m h2m
      simp only [mem_filter] at h1m h2m
      exact hne (h1m.2.symm.trans h2m.2)
    rw [hsplit, Finset.card_union_of_disjoint hdisjM]
    omega
  · by_cases hp1 : P1.Nonempty <;> by_cases hp2 : P2.Nonempty
    · rcases hp1 with ⟨x1, hx1⟩
      rcases hp2 with ⟨x2, hx2⟩
      have hxne : x1 ≠ x2 := Finset.disjoint_left.mp hdisj hx1
        |> fun h => fun heq => h (heq ▸ hx2)
      refine ⟨{(h1, x1), (h2, x2)}, ⟨?_, ?_⟩, ?_⟩
      · intro e he
        simp only [mem_insert, mem_singleton] at he
        rcases he with rfl | rfl <;> simp [hx1, hx2]
      · intro a ha b hb hab
        simp only [mem_insert, mem_singleton] at ha hb
        rcases ha with rfl | rfl <;> rcases hb with rfl | rfl
        · exact absurd rfl hab
        · exact ⟨hne, hxne⟩
        · exact ⟨hne.symm, hxne.symm⟩
        · exact absurd rfl hab
      · have hpairne : (h1, x1) ≠ (h2, x2) := fun h => hne (congrArg Prod.fst h)
        have h1ne : P1.Nonempty := ⟨x1, hx1⟩
        have h2ne : P2.Nonempty := ⟨x2, hx2⟩
        rw [card_pair hpairne]
        simp [h1ne, h2ne]
    · rcases hp1 with ⟨x1, hx1⟩
      have h1ne : P1.Nonempty := ⟨x1, hx1⟩
      refine ⟨{(h1, x1)}, ⟨?_, ?_⟩, ?_⟩
      · intro e he; simp only [mem_singleton] at he; subst he; exact Or.inl ⟨rfl, hx1⟩
      · intro a ha b hb hab; simp only [mem_singleton] at ha hb; subst ha; subst hb; exact absurd rfl hab
      · simp [h1ne, hp2]
    · rcases hp2 with ⟨x2, hx2⟩
      have h2ne : P2.Nonempty := ⟨x2, hx2⟩
      refine ⟨{(h2, x2)}, ⟨?_, ?_⟩, ?_⟩
      · intro e he; simp only [mem_singleton] at he; subst he; exact Or.inr ⟨rfl, hx2⟩
      · intro a ha b hb hab; simp only [mem_singleton] at ha hb; subst ha; subst hb; exact absurd rfl hab
      · simp [hp1, h2ne]
    · refine ⟨∅, ⟨by simp, by simp⟩, by simp [hp1, hp2]⟩

end PairExclusion
