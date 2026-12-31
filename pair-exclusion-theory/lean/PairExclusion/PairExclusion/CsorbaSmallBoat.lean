import PairExclusion.Basic
import PairExclusion.TierA
import PairExclusion.Deadlock

/-!
# Csorba-Hurkens-Woeginger (2010/2012) Small-Boat Characterization (Theorem 3.1)

Formalizes Csorba, Hurkens, and Woeginger's exact `τ`-uniform characterization of small-boat
solvability (`Solvable G τ`) for all graphs `G` and all `τ ≥ 1`, together with the bipartite
multiple-MVC, cross-MVC, and unique-independent-MVC corollaries (Section 7.2).

1. `CsorbaPartition`: structural partition `(Y, X1, X2, X3, Y1, Y2)`.
2. `solvable_of_csorbaPartition`: explicit 5-phase ferrying schedule (`(←)` direction).
3. `csorbaPartition_of_two_mvcs`, `solvable_of_two_mvcs`,
   `csorbaPartition_of_bipartite_cross_mvc`, `solvable_of_bipartite_cross_mvc`,
   `solvable_of_bipartite_not_safe_mvc`: multiple-MVC and bipartite cross-MVC corollaries.
4. `csorbaPartition_of_solvable`: minimum-length plan analysis (`(→)` direction).
5. `csorba_theorem_3_1`, `unique_mvc_strict_hall`, `csorba_unique_independent_mvc_iff`:
   Theorem 3.1 equivalence and reduction under a unique independent MVC.
-/

namespace PairExclusion

open Finset

variable {V : Type*} [Fintype V] [DecidableEq V]

/-- Csorba-Hurkens-Woeginger Theorem 3.1 witness partition for small-boat solvability at
capacity `τ`. -/
def CsorbaPartition (G : SimpleGraph V) (τ : ℕ)
    (Y X1 X2 X3 Y1 Y2 : Finset V) : Prop :=
  IsVC G Y ∧ Y.card = τ ∧
  Y1 ⊆ Y ∧ Y2 ⊆ Y ∧
  X1 ∪ X2 ∪ X3 = univ \ Y ∧
  Disjoint X1 X2 ∧ Disjoint X1 X3 ∧ Disjoint X2 X3 ∧
  Safe G (X1 ∪ Y1) ∧ (X1.Nonempty → Y1.Nonempty) ∧
  Safe G (X2 ∪ Y2) ∧ (X2.Nonempty → Y2.Nonempty) ∧
  X3.card ≤ Y1.card + Y2.card

/-! ## Private Execution & Set-Theory Helpers -/

omit [Fintype V] [DecidableEq V] in
private lemma safe_subset {G : SimpleGraph V} {A B : Finset V}
    (hA : Safe G A) (hBA : B ⊆ A) : Safe G B :=
  fun u hu v hv huv => hA u (hBA hu) v (hBA hv) huv

omit [Fintype V] [DecidableEq V] in
private lemma disjoint_mono {A A' B B' : Finset V}
    (hA : A ⊆ A') (hB : B ⊆ B') (h : Disjoint A' B') : Disjoint A B :=
  Finset.disjoint_of_subset_left hA (Finset.disjoint_of_subset_right hB h)

private lemma sdiff_inter_union_inter (Y S : Finset V) :
    ((univ \ Y) ∩ S) ∪ (Y ∩ S) = S := by
  rw [← Finset.union_inter_distrib_right, Finset.sdiff_union_self_eq_union]
  simp

private lemma isVC_of_safe_compl {G : SimpleGraph V} {K : Finset V}
    (hsafe : Safe G (univ \ K)) : IsVC G K := by
  intro u v huv
  by_contra hnot
  rw [not_or] at hnot
  exact hsafe u (mem_sdiff.mpr ⟨mem_univ u, hnot.1⟩)
              v (mem_sdiff.mpr ⟨mem_univ v, hnot.2⟩) huv

private def exec (s : State V) : List (Finset V) → State V
  | [] => s
  | S :: p => exec (s.move S) p

private def ValidFrom (G : SimpleGraph V) (C : ℕ) : State V → List (Finset V) → Prop
  | _, [] => True
  | s, S :: p => Legal G C s S ∧ ValidFrom G C (s.move S) p

omit [Fintype V] in
private lemma exec_append (s : State V) (p q : List (Finset V)) :
    exec s (p ++ q) = exec (exec s p) q := by
  induction p generalizing s with
  | nil => rfl
  | cons S p ih => simp only [List.cons_append, exec]; exact ih (s.move S)

private lemma validFrom_append (G : SimpleGraph V) (C : ℕ) (s : State V)
    (p q : List (Finset V)) :
    ValidFrom G C s (p ++ q) ↔ ValidFrom G C s p ∧ ValidFrom G C (exec s p) q := by
  induction p generalizing s with
  | nil => simp [ValidFrom, exec]
  | cons S p ih =>
      simp only [List.cons_append, ValidFrom, exec]
      rw [ih (s.move S), and_assoc]

private lemma solves_append_iff (G : SimpleGraph V) (C : ℕ) (s : State V)
    (p q : List (Finset V)) :
    Solves G C s (p ++ q) ↔ ValidFrom G C s p ∧ Solves G C (exec s p) q := by
  induction p generalizing s with
  | nil => simp [ValidFrom, exec]
  | cons S p ih =>
      simp only [List.cons_append, Solves, ValidFrom, exec]
      rw [ih (s.move S), and_assoc]

omit [Fintype V] [DecidableEq V] in
private lemma exists_chunk {A : Finset V} (hAne : A.Nonempty) {k : ℕ} (hk : 1 ≤ k) :
    ∃ S ⊆ A, 1 ≤ S.card ∧ S.card ≤ k := by
  by_cases hle : A.card ≤ k
  · exact ⟨A, Subset.rfl, Finset.card_pos.mpr hAne, hle⟩
  · have hge : k ≤ A.card := by omega
    obtain ⟨S, hSA, hScard⟩ := Finset.exists_subset_card_eq hge
    exact ⟨S, hSA, by omega, by omega⟩

/-! ## Section 1: Backward Direction (`solvable_of_csorbaPartition`) -/

private lemma phase2_shuttle_X1 (G : SimpleGraph V) (τ : ℕ)
    (Y X1 X2 X3 Y1 : Finset V)
    (hYcard : Y.card = τ) (hY1 : Y1 ⊆ Y)
    (hXpart : X1 ∪ X2 ∪ X3 = univ \ Y)
    (hD12 : Disjoint X1 X2) (hD13 : Disjoint X1 X3)
    (hSafeX : Safe G (univ \ Y))
    (hSafe1 : Safe G (X1 ∪ Y1)) (hNE1 : X1.Nonempty → Y1.Nonempty)
    (A : Finset V) (hAX1 : A ⊆ X1) :
    ∃ p, ValidFrom G τ ⟨A ∪ (X2 ∪ X3), false⟩ p ∧
         exec ⟨A ∪ (X2 ∪ X3), false⟩ p = ⟨X2 ∪ X3, false⟩ := by
  by_cases hA : A = ∅
  · subst hA
    exact ⟨[], trivial, by simp [exec]⟩
  · have hAne : A.Nonempty := Finset.nonempty_iff_ne_empty.mpr hA
    have hX1ne : X1.Nonempty := hAne.mono hAX1
    have hY1ne : Y1.Nonempty := hNE1 hX1ne
    have hY1pos : 1 ≤ Y1.card := Finset.card_pos.mpr hY1ne
    obtain ⟨S, hSA, hSpos, hSleY1⟩ := exists_chunk hAne hY1pos
    have hAS_sub : A \ S ⊆ X1 := Finset.sdiff_subset.trans hAX1
    have hAS_lt : (A \ S).card < A.card := by
      have hScard : S.card ≤ A.card := Finset.card_le_card hSA
      rw [Finset.card_sdiff_of_subset hSA]
      omega
    obtain ⟨p', hp'val, hp'exec⟩ := phase2_shuttle_X1 G τ Y X1 X2 X3 Y1
      hYcard hY1 hXpart hD12 hD13 hSafeX hSafe1 hNE1 (A \ S) hAS_sub
    have hdisj_XY : Disjoint (univ \ Y) Y := Finset.sdiff_disjoint
    have hA_subX : A ⊆ univ \ Y := by
      intro x hx
      rw [← hXpart]
      exact mem_union_left _ (mem_union_left _ (hAX1 hx))
    have hX23_subX : X2 ∪ X3 ⊆ univ \ Y := by
      intro x hx
      rw [← hXpart]
      rcases mem_union.mp hx with h | h
      · exact mem_union_left _ (mem_union_right _ h)
      · exact mem_union_right _ h
    have hdisj_AY : Disjoint A Y := Finset.disjoint_of_subset_left hA_subX hdisj_XY
    have hdisj_X23Y : Disjoint (X2 ∪ X3) Y := Finset.disjoint_of_subset_left hX23_subX hdisj_XY
    have hdisj_A_X23 : Disjoint A (X2 ∪ X3) := by
      rw [Finset.disjoint_union_right]
      exact ⟨Finset.disjoint_of_subset_left hAX1 hD12,
             Finset.disjoint_of_subset_left hAX1 hD13⟩
    have hdisj_S_X23 : Disjoint S (X2 ∪ X3) := Finset.disjoint_of_subset_left hSA hdisj_A_X23
    have hdisj_S_YY1 : Disjoint S (Y \ Y1) :=
      disjoint_mono hSA Finset.sdiff_subset hdisj_AY
    -- Step 1: Return Y \ Y1 from ⟨A ∪ (X2 ∪ X3), false⟩
    have hsub1 : Y \ Y1 ⊆ univ \ (A ∪ (X2 ∪ X3)) := by
      intro y hy
      refine mem_sdiff.mpr ⟨mem_univ y, fun hyL => ?_⟩
      rcases mem_union.mp hyL with hyA | hy23
      · exact Finset.disjoint_left.mp hdisj_AY hyA (Finset.sdiff_subset hy)
      · exact Finset.disjoint_left.mp hdisj_X23Y hy23 (Finset.sdiff_subset hy)
    have hcard1 : (Y \ Y1).card ≤ τ := by
      calc (Y \ Y1).card ≤ Y.card := Finset.card_le_card Finset.sdiff_subset
        _ = τ := hYcard
    have hR1_sub : (univ \ (A ∪ (X2 ∪ X3))) \ (Y \ Y1) ⊆ X1 ∪ Y1 := by
      intro x hx
      rw [mem_sdiff, mem_sdiff, mem_union, not_or] at hx
      by_cases hxY : x ∈ Y
      · exact mem_union_right _ (by
          by_contra hxY1
          exact hx.2 (mem_sdiff.mpr ⟨hxY, hxY1⟩))
      · have hxX : x ∈ X1 ∪ X2 ∪ X3 := by rw [hXpart]; exact mem_sdiff.mpr ⟨mem_univ x, hxY⟩
        rcases mem_union.mp hxX with hx12 | hx3
        · rcases mem_union.mp hx12 with hx1 | hx2
          · exact mem_union_left _ hx1
          · exact absurd (mem_union_left _ hx2) hx.1.2.2
        · exact absurd (mem_union_right _ hx3) hx.1.2.2
    have hsafe1 : Safe G ((univ \ (A ∪ (X2 ∪ X3))) \ (Y \ Y1)) := safe_subset hSafe1 hR1_sub
    -- Step 2: Forward (Y \ Y1) ∪ S from ⟨(A ∪ (X2 ∪ X3)) ∪ (Y \ Y1), true⟩
    have hsub2 : (Y \ Y1) ∪ S ⊆ (A ∪ (X2 ∪ X3)) ∪ (Y \ Y1) :=
      Finset.union_subset Finset.subset_union_right
        (hSA.trans (Finset.Subset.trans Finset.subset_union_left Finset.subset_union_left))
    have hcard2 : ((Y \ Y1) ∪ S).card ≤ τ := by
      rw [Finset.card_union_of_disjoint hdisj_S_YY1.symm, Finset.card_sdiff_of_subset hY1, hYcard]
      have hY1le : Y1.card ≤ τ := hYcard ▸ Finset.card_le_card hY1
      omega
    have hL2_eq : ((A ∪ (X2 ∪ X3)) ∪ (Y \ Y1)) \ ((Y \ Y1) ∪ S) = (A \ S) ∪ (X2 ∪ X3) := by
      ext x
      simp only [mem_sdiff, mem_union]
      constructor
      · rintro ⟨(hxA | hx23) | hxYY1, hnot⟩
        · exact Or.inl ⟨hxA, fun hxS => hnot (Or.inr hxS)⟩
        · exact Or.inr hx23
        · exact absurd (Or.inl hxYY1) hnot
      · rintro (⟨hxA, hxS⟩ | hx23)
        · refine ⟨Or.inl (Or.inl hxA), ?_⟩
          rintro (hxYY1 | hxS')
          · exact Finset.disjoint_left.mp hdisj_AY hxA hxYY1.1
          · exact hxS hxS'
        · refine ⟨Or.inl (Or.inr hx23), ?_⟩
          rintro (hxYY1 | hxS')
          · exact Finset.disjoint_left.mp hdisj_X23Y (mem_union.mpr hx23) hxYY1.1
          · exact Finset.disjoint_left.mp hdisj_S_X23 hxS' (mem_union.mpr hx23)
    have hL2_sub : ((A ∪ (X2 ∪ X3)) ∪ (Y \ Y1)) \ ((Y \ Y1) ∪ S) ⊆ univ \ Y := by
      rw [hL2_eq]
      exact Finset.union_subset
        (hAS_sub.trans (fun x hx => by rw [← hXpart]; exact mem_union_left _ (mem_union_left _ hx)))
        hX23_subX
    have hsafe2 : Safe G (((A ∪ (X2 ∪ X3)) ∪ (Y \ Y1)) \ ((Y \ Y1) ∪ S)) :=
      safe_subset hSafeX hL2_sub
    refine ⟨[Y \ Y1, (Y \ Y1) ∪ S] ++ p', ?_, ?_⟩
    · rw [validFrom_append]
      refine ⟨?_, ?_⟩
      · simp only [ValidFrom, Legal, State.here, State.move, Bool.false_eq_true, ↓reduceIte]
        refine ⟨⟨hsub1, hcard1, hsafe1⟩, ⟨hsub2, hcard2, hsafe2⟩, trivial⟩
      · simpa only [exec, State.move, Bool.false_eq_true, ↓reduceIte, hL2_eq] using hp'val
    · rw [exec_append]
      simpa only [exec, State.move, Bool.false_eq_true, ↓reduceIte, hL2_eq] using hp'exec
termination_by A.card

private lemma phase4_shuttle_X2 (G : SimpleGraph V) (τ : ℕ)
    (Y X1 X2 X3 Y2 : Finset V)
    (hYcard : Y.card = τ) (hY2 : Y2 ⊆ Y)
    (hXpart : X1 ∪ X2 ∪ X3 = univ \ Y)
    (hD12 : Disjoint X1 X2) (hD23 : Disjoint X2 X3)
    (hSafeX : Safe G (univ \ Y))
    (hSafe2 : Safe G (X2 ∪ Y2)) (hNE2 : X2.Nonempty → Y2.Nonempty)
    (B : Finset V) (hBX2 : B ⊆ X2) :
    ∃ p, ValidFrom G τ ⟨Y2 ∪ B, false⟩ p ∧
         exec ⟨Y2 ∪ B, false⟩ p = ⟨Y2, false⟩ := by
  by_cases hB : B = ∅
  · subst hB
    exact ⟨[], trivial, by simp [exec]⟩
  · have hBne : B.Nonempty := Finset.nonempty_iff_ne_empty.mpr hB
    have hX2ne : X2.Nonempty := hBne.mono hBX2
    have hY2ne : Y2.Nonempty := hNE2 hX2ne
    have hY2pos : 1 ≤ Y2.card := Finset.card_pos.mpr hY2ne
    obtain ⟨S, hSB, hSpos, hSleY2⟩ := exists_chunk hBne hY2pos
    have hBS_sub : B \ S ⊆ X2 := Finset.sdiff_subset.trans hBX2
    have hBS_lt : (B \ S).card < B.card := by
      have hScard : S.card ≤ B.card := Finset.card_le_card hSB
      rw [Finset.card_sdiff_of_subset hSB]
      omega
    obtain ⟨p', hp'val, hp'exec⟩ := phase4_shuttle_X2 G τ Y X1 X2 X3 Y2
      hYcard hY2 hXpart hD12 hD23 hSafeX hSafe2 hNE2 (B \ S) hBS_sub
    have hdisj_XY : Disjoint (univ \ Y) Y := Finset.sdiff_disjoint
    have hB_subX : B ⊆ univ \ Y := by
      intro x hx
      rw [← hXpart]
      exact mem_union_left _ (mem_union_right _ (hBX2 hx))
    have hdisj_BY : Disjoint B Y := Finset.disjoint_of_subset_left hB_subX hdisj_XY
    have hdisj_BY2 : Disjoint B Y2 := Finset.disjoint_of_subset_right hY2 hdisj_BY
    have hdisj_SY : Disjoint S Y := Finset.disjoint_of_subset_left hSB hdisj_BY
    have hdisj_S_YY2 : Disjoint S (Y \ Y2) := Finset.disjoint_of_subset_right Finset.sdiff_subset hdisj_SY
    -- Step 1: Return Y \ Y2 from ⟨Y2 ∪ B, false⟩
    have hsub1 : Y \ Y2 ⊆ univ \ (Y2 ∪ B) := by
      intro y hy
      refine mem_sdiff.mpr ⟨mem_univ y, fun hyL => ?_⟩
      rcases mem_union.mp hyL with hy2 | hyB
      · exact (mem_sdiff.mp hy).2 hy2
      · exact Finset.disjoint_left.mp hdisj_BY hyB (Finset.sdiff_subset hy)
    have hcard1 : (Y \ Y2).card ≤ τ := by
      calc (Y \ Y2).card ≤ Y.card := Finset.card_le_card Finset.sdiff_subset
        _ = τ := hYcard
    have hR1_sub : (univ \ (Y2 ∪ B)) \ (Y \ Y2) ⊆ univ \ Y := by
      intro x hx
      rw [mem_sdiff, mem_sdiff, mem_union, not_or] at hx
      refine mem_sdiff.mpr ⟨mem_univ x, fun hxY => ?_⟩
      exact hx.2 (mem_sdiff.mpr ⟨hxY, hx.1.2.1⟩)
    have hsafe1 : Safe G ((univ \ (Y2 ∪ B)) \ (Y \ Y2)) := safe_subset hSafeX hR1_sub
    -- Step 2: Forward (Y \ Y2) ∪ S from ⟨(Y2 ∪ B) ∪ (Y \ Y2), true⟩
    have hsub2 : (Y \ Y2) ∪ S ⊆ (Y2 ∪ B) ∪ (Y \ Y2) :=
      Finset.union_subset Finset.subset_union_right
        (hSB.trans (Finset.Subset.trans Finset.subset_union_right Finset.subset_union_left))
    have hcard2 : ((Y \ Y2) ∪ S).card ≤ τ := by
      rw [Finset.card_union_of_disjoint hdisj_S_YY2.symm, Finset.card_sdiff_of_subset hY2, hYcard]
      have hY2le : Y2.card ≤ τ := hYcard ▸ Finset.card_le_card hY2
      omega
    have hL2_eq : ((Y2 ∪ B) ∪ (Y \ Y2)) \ ((Y \ Y2) ∪ S) = Y2 ∪ (B \ S) := by
      ext x
      simp only [mem_sdiff, mem_union]
      constructor
      · rintro ⟨(hxY2 | hxB) | hxYY2, hnot⟩
        · exact Or.inl hxY2
        · exact Or.inr ⟨hxB, fun hxS => hnot (Or.inr hxS)⟩
        · exact absurd (Or.inl hxYY2) hnot
      · rintro (hxY2 | ⟨hxB, hxS⟩)
        · refine ⟨Or.inl (Or.inl hxY2), ?_⟩
          rintro (hxYY2 | hxS')
          · exact hxYY2.2 hxY2
          · exact Finset.disjoint_left.mp hdisj_BY2 (hSB hxS') hxY2
        · refine ⟨Or.inl (Or.inr hxB), ?_⟩
          rintro (hxYY2 | hxS')
          · exact Finset.disjoint_left.mp hdisj_BY hxB hxYY2.1
          · exact hxS hxS'
    have hL2_sub : ((Y2 ∪ B) ∪ (Y \ Y2)) \ ((Y \ Y2) ∪ S) ⊆ X2 ∪ Y2 := by
      rw [hL2_eq]
      intro x hx
      rcases mem_union.mp hx with hxY2 | hxBS
      · exact mem_union_right _ hxY2
      · exact mem_union_left _ (hBS_sub hxBS)
    have hsafe2 : Safe G (((Y2 ∪ B) ∪ (Y \ Y2)) \ ((Y \ Y2) ∪ S)) := safe_subset hSafe2 hL2_sub
    refine ⟨[Y \ Y2, (Y \ Y2) ∪ S] ++ p', ?_, ?_⟩
    · rw [validFrom_append]
      refine ⟨?_, ?_⟩
      · simp only [ValidFrom, Legal, State.here, State.move, Bool.false_eq_true, ↓reduceIte]
        refine ⟨⟨hsub1, hcard1, hsafe1⟩, ⟨hsub2, hcard2, hsafe2⟩, trivial⟩
      · simpa only [exec, State.move, Bool.false_eq_true, ↓reduceIte, hL2_eq] using hp'val
    · rw [exec_append]
      simpa only [exec, State.move, Bool.false_eq_true, ↓reduceIte, hL2_eq] using hp'exec
termination_by B.card

omit [Fintype V] in
private lemma split_X3 (X3 : Finset V) (a b : ℕ) (hle : X3.card ≤ a + b) :
    ∃ X3a X3b, X3a ∪ X3b = X3 ∧ Disjoint X3a X3b ∧ X3a.card ≤ a ∧ X3b.card ≤ b := by
  by_cases ha : X3.card ≤ a
  · exact ⟨X3, ∅, union_empty _, disjoint_empty_right _, ha, Nat.zero_le _⟩
  · have hge : a ≤ X3.card := by omega
    obtain ⟨X3a, hsub, hcard⟩ := Finset.exists_subset_card_eq hge
    refine ⟨X3a, X3 \ X3a, Finset.union_sdiff_of_subset hsub, disjoint_sdiff_self_right, by omega, ?_⟩
    rw [Finset.card_sdiff_of_subset hsub]
    omega

/-- **Csorba Theorem 3.1 (`(←)` direction)**: any `CsorbaPartition` yields a valid ferrying
schedule at capacity `τ` via the 5-phase construction. -/
theorem solvable_of_csorbaPartition (G : SimpleGraph V) (τ : ℕ)
    (Y X1 X2 X3 Y1 Y2 : Finset V)
    (hpart : CsorbaPartition G τ Y X1 X2 X3 Y1 Y2) :
    Solvable G τ := by
  rcases hpart with ⟨hvc, hYcard, hY1, hY2, hXpart, hD12, hD13, hD23,
    hSafe1, hNE1, hSafe2, hNE2, hX3card⟩
  have hSafeX : Safe G (univ \ Y) := edgeless_satellites G Y hvc
  have hdisj_XY : Disjoint (univ \ Y) Y := Finset.sdiff_disjoint
  have hX1_sub : X1 ⊆ univ \ Y := fun x hx => by
    rw [← hXpart]; exact mem_union_left _ (mem_union_left _ hx)
  have hX2_sub : X2 ⊆ univ \ Y := fun x hx => by
    rw [← hXpart]; exact mem_union_left _ (mem_union_right _ hx)
  have hX3_sub : X3 ⊆ univ \ Y := fun x hx => by
    rw [← hXpart]; exact mem_union_right _ hx
  have hdisj_X1Y : Disjoint X1 Y := Finset.disjoint_of_subset_left hX1_sub hdisj_XY
  have hdisj_X2Y : Disjoint X2 Y := Finset.disjoint_of_subset_left hX2_sub hdisj_XY
  have hdisj_X3Y : Disjoint X3 Y := Finset.disjoint_of_subset_left hX3_sub hdisj_XY
  -- Phase 1: [Y] from State.init to ⟨X1 ∪ (X2 ∪ X3), false⟩
  have hp1_val : ValidFrom G τ State.init [Y] := by
    simp only [ValidFrom, Legal, State.init, State.here, ite_true]
    exact ⟨⟨subset_univ Y, le_of_eq hYcard, hSafeX⟩, trivial⟩
  have hp1_exec : exec State.init [Y] = ⟨X1 ∪ (X2 ∪ X3), false⟩ := by
    simp only [exec, State.init, State.move, ite_true]
    rw [← hXpart, union_assoc]
  -- Phase 2: shuttle X1 from L to R while Y1 stays on R
  obtain ⟨p2, hp2_val, hp2_exec⟩ := phase2_shuttle_X1 G τ Y X1 X2 X3 Y1
    hYcard hY1 hXpart hD12 hD13 hSafeX hSafe1 hNE1 X1 Subset.rfl
  -- Phase 3: split X3 = X3a ⊔ X3b and swap Y \ Y1 / Y / Y \ Y2
  obtain ⟨X3a, X3b, hX3_eq, hD3ab, h3a_card, h3b_card⟩ :=
    split_X3 X3 Y1.card Y2.card hX3card
  have hX3a_sub : X3a ⊆ X3 := by rw [← hX3_eq]; exact Finset.subset_union_left
  have hX3b_sub : X3b ⊆ X3 := by rw [← hX3_eq]; exact Finset.subset_union_right
  have hdisj_X3aY : Disjoint X3a Y := Finset.disjoint_of_subset_left hX3a_sub hdisj_X3Y
  have hdisj_X3bY : Disjoint X3b Y := Finset.disjoint_of_subset_left hX3b_sub hdisj_X3Y
  have hdisj_X2_X3a : Disjoint X2 X3a := Finset.disjoint_of_subset_right hX3a_sub hD23
  have hdisj_X2_X3b : Disjoint X2 X3b := Finset.disjoint_of_subset_right hX3b_sub hD23
  have hdisj_X3a_YY1 : Disjoint X3a (Y \ Y1) :=
    Finset.disjoint_of_subset_right Finset.sdiff_subset hdisj_X3aY
  have hdisj_X3b_YY2 : Disjoint X3b (Y \ Y2) :=
    Finset.disjoint_of_subset_right Finset.sdiff_subset hdisj_X3bY
  -- Phase 3 step 1: return Y \ Y1 from ⟨X2 ∪ X3, false⟩
  have hp3_1_leg : Legal G τ ⟨X2 ∪ X3, false⟩ (Y \ Y1) := by
    refine ⟨?_, ?_, ?_⟩
    · intro y hy
      refine mem_sdiff.mpr ⟨mem_univ y, fun hyL => ?_⟩
      rcases mem_union.mp hyL with hy2 | hy3
      · exact Finset.disjoint_left.mp hdisj_X2Y hy2 (Finset.sdiff_subset hy)
      · exact Finset.disjoint_left.mp hdisj_X3Y hy3 (Finset.sdiff_subset hy)
    · calc (Y \ Y1).card ≤ Y.card := Finset.card_le_card Finset.sdiff_subset
        _ = τ := hYcard
    · refine safe_subset hSafe1 ?_
      intro x hx
      simp only [State.here, Bool.false_eq_true, ↓reduceIte, mem_sdiff, mem_union, not_or] at hx
      by_cases hxY : x ∈ Y
      · exact mem_union_right _ (by by_contra hxY1; exact hx.2 ⟨hxY, hxY1⟩)
      · have hxX : x ∈ X1 ∪ X2 ∪ X3 := by rw [hXpart]; exact mem_sdiff.mpr ⟨mem_univ x, hxY⟩
        rcases mem_union.mp hxX with hx12 | hx3
        · rcases mem_union.mp hx12 with hx1 | hx2
          · exact mem_union_left _ hx1
          · exact absurd hx2 hx.1.2.1
        · exact absurd hx3 hx.1.2.2
  -- Phase 3 step 2: forward (Y \ Y1) ∪ X3a from ⟨(X2 ∪ X3) ∪ (Y \ Y1), true⟩
  have hp3_2_left : ((X2 ∪ X3) ∪ (Y \ Y1)) \ ((Y \ Y1) ∪ X3a) = X2 ∪ X3b := by
    ext x
    simp only [mem_sdiff, mem_union]
    constructor
    · rintro ⟨(hx2 | hx3) | hxYY1, hnot⟩
      · exact Or.inl hx2
      · rw [← hX3_eq, mem_union] at hx3
        rcases hx3 with hx3a | hx3b
        · exact absurd (Or.inr hx3a) hnot
        · exact Or.inr hx3b
      · exact absurd (Or.inl hxYY1) hnot
    · rintro (hx2 | hx3b)
      · refine ⟨Or.inl (Or.inl hx2), ?_⟩
        rintro (hxYY1 | hx3a)
        · exact Finset.disjoint_left.mp hdisj_X2Y hx2 hxYY1.1
        · exact Finset.disjoint_left.mp hdisj_X2_X3a hx2 hx3a
      · refine ⟨Or.inl (Or.inr (hX3b_sub hx3b)), ?_⟩
        rintro (hxYY1 | hx3a)
        · exact Finset.disjoint_left.mp hdisj_X3bY hx3b hxYY1.1
        · exact Finset.disjoint_left.mp hD3ab hx3a hx3b
  have hp3_2_leg : Legal G τ ⟨(X2 ∪ X3) ∪ (Y \ Y1), true⟩ ((Y \ Y1) ∪ X3a) := by
    refine ⟨?_, ?_, ?_⟩
    · simp only [State.here, ite_true]
      exact Finset.union_subset Finset.subset_union_right
        (hX3a_sub.trans (Finset.Subset.trans Finset.subset_union_right Finset.subset_union_left))
    · rw [Finset.card_union_of_disjoint hdisj_X3a_YY1.symm, Finset.card_sdiff_of_subset hY1, hYcard]
      have hY1le : Y1.card ≤ τ := hYcard ▸ Finset.card_le_card hY1
      omega
    · simp only [State.here, ite_true, hp3_2_left]
      exact safe_subset hSafeX (Finset.union_subset hX2_sub (hX3b_sub.trans hX3_sub))
  -- Phase 3 step 3: return Y from ⟨X2 ∪ X3b, false⟩
  have hp3_3_leg : Legal G τ ⟨X2 ∪ X3b, false⟩ Y := by
    refine ⟨?_, le_of_eq hYcard, ?_⟩
    · intro y hy
      refine mem_sdiff.mpr ⟨mem_univ y, fun hyL => ?_⟩
      rcases mem_union.mp hyL with hy2 | hy3b
      · exact Finset.disjoint_left.mp hdisj_X2Y hy2 hy
      · exact Finset.disjoint_left.mp hdisj_X3bY hy3b hy
    · refine safe_subset hSafeX ?_
      intro x hx
      simp only [State.here, Bool.false_eq_true, ↓reduceIte, mem_sdiff] at hx
      exact mem_sdiff.mpr ⟨mem_univ x, hx.2⟩
  -- Phase 3 step 4: forward (Y \ Y2) ∪ X3b from ⟨(X2 ∪ X3b) ∪ Y, true⟩
  have hp3_4_left : ((X2 ∪ X3b) ∪ Y) \ ((Y \ Y2) ∪ X3b) = Y2 ∪ X2 := by
    ext x
    simp only [mem_sdiff, mem_union]
    constructor
    · rintro ⟨(hx2 | hx3b) | hxY, hnot⟩
      · exact Or.inr hx2
      · exact absurd (Or.inr hx3b) hnot
      · exact Or.inl (by by_contra hxY2; exact hnot (Or.inl ⟨hxY, hxY2⟩))
    · rintro (hxY2 | hx2)
      · refine ⟨Or.inr (hY2 hxY2), ?_⟩
        rintro (hxYY2 | hx3b)
        · exact hxYY2.2 hxY2
        · exact Finset.disjoint_left.mp hdisj_X3bY hx3b (hY2 hxY2)
      · refine ⟨Or.inl (Or.inl hx2), ?_⟩
        rintro (hxYY2 | hx3b)
        · exact Finset.disjoint_left.mp hdisj_X2Y hx2 hxYY2.1
        · exact Finset.disjoint_left.mp hdisj_X2_X3b hx2 hx3b
  have hp3_4_leg : Legal G τ ⟨(X2 ∪ X3b) ∪ Y, true⟩ ((Y \ Y2) ∪ X3b) := by
    refine ⟨?_, ?_, ?_⟩
    · simp only [State.here, ite_true]
      exact Finset.union_subset (Finset.sdiff_subset.trans Finset.subset_union_right)
        (Finset.subset_union_right.trans Finset.subset_union_left)
    · rw [Finset.card_union_of_disjoint hdisj_X3b_YY2.symm, Finset.card_sdiff_of_subset hY2, hYcard]
      have hY2le : Y2.card ≤ τ := hYcard ▸ Finset.card_le_card hY2
      omega
    · simp only [State.here, ite_true, hp3_4_left]
      exact safe_subset hSafe2 (fun x hx => by rw [union_comm]; exact hx)
  let p3 : List (Finset V) := [Y \ Y1, (Y \ Y1) ∪ X3a, Y, (Y \ Y2) ∪ X3b]
  have hp3_val : ValidFrom G τ ⟨X2 ∪ X3, false⟩ p3 := by
    refine ⟨hp3_1_leg, ?_⟩
    simp only [State.move, Bool.false_eq_true, ↓reduceIte]
    refine ⟨hp3_2_leg, ?_⟩
    simp only [State.move, ite_true, hp3_2_left]
    refine ⟨hp3_3_leg, ?_⟩
    simp only [State.move, Bool.false_eq_true, ↓reduceIte]
    exact ⟨hp3_4_leg, trivial⟩
  have hp3_exec : exec ⟨X2 ∪ X3, false⟩ p3 = ⟨Y2 ∪ X2, false⟩ := by
    simp only [p3, exec, State.move, Bool.false_eq_true, ↓reduceIte,
      hp3_2_left, hp3_4_left]
  -- Phase 4: shuttle X2 from L to R while Y2 stays on L
  obtain ⟨p4, hp4_val, hp4_exec⟩ := phase4_shuttle_X2 G τ Y X1 X2 X3 Y2
    hYcard hY2 hXpart hD12 hD23 hSafeX hSafe2 hNE2 X2 Subset.rfl
  -- Phase 5: return Y \ Y2, then final forward Y
  have hp5_sol : Solves G τ ⟨Y2, false⟩ [Y \ Y2, Y] := by
    have hY2_union : Y2 ∪ (Y \ Y2) = Y := Finset.union_sdiff_of_subset hY2
    simp only [Solves, Legal, State.here, State.move, Bool.false_eq_true, ↓reduceIte,
      hY2_union, sdiff_self]
    refine ⟨⟨?_, ?_, ?_⟩, ⟨subset_refl Y, le_of_eq hYcard, fun u hu => by simp at hu⟩,
      bot_eq_empty, trivial⟩
    · intro y hy
      exact mem_sdiff.mpr ⟨mem_univ y, (mem_sdiff.mp hy).2⟩
    · calc (Y \ Y2).card ≤ Y.card := Finset.card_le_card Finset.sdiff_subset
        _ = τ := hYcard
    · refine safe_subset hSafeX ?_
      intro x hx
      rw [mem_sdiff, mem_sdiff] at hx
      refine mem_sdiff.mpr ⟨mem_univ x, fun hxY => ?_⟩
      exact hx.2 (mem_sdiff.mpr ⟨hxY, hx.1.2⟩)
  -- Assemble all 5 phases
  refine ⟨[Y] ++ p2 ++ p3 ++ p4 ++ [Y \ Y2, Y], ?_⟩
  change Solves G τ State.init ([Y] ++ p2 ++ p3 ++ p4 ++ [Y \ Y2, Y])
  rw [solves_append_iff]
  refine ⟨?_, ?_⟩
  · rw [validFrom_append]; refine ⟨?_, ?_⟩
    · rw [validFrom_append]; refine ⟨?_, ?_⟩
      · rw [validFrom_append]; exact ⟨hp1_val, hp1_exec ▸ hp2_val⟩
      · rw [exec_append, hp1_exec, hp2_exec]; exact hp3_val
    · rw [exec_append, exec_append, hp1_exec, hp2_exec, hp3_exec]; exact hp4_val
  · rw [exec_append, exec_append, exec_append, hp1_exec, hp2_exec, hp3_exec, hp4_exec]
    exact hp5_sol

/-! ## Section 2: Multiple MVCs & Bipartite Cross-MVC Corollaries -/

/-- Any two distinct minimum vertex covers `Y ≠ Y'` yield a `CsorbaPartition` for `G`
(for arbitrary graphs `G`, not just bipartite). -/
theorem csorbaPartition_of_two_mvcs (G : SimpleGraph V) (τ : ℕ) (Y Y' : Finset V)
    (hvc : IsVC G Y) (hcard : Y.card = τ)
    (hvc' : IsVC G Y') (hcard' : Y'.card = τ) (hne : Y ≠ Y') :
    CsorbaPartition G τ Y ((univ \ Y) \ (Y' \ Y)) ∅ (Y' \ Y) (Y \ Y') (Y \ Y') := by
  have hSafeY' : Safe G (univ \ Y') := edgeless_satellites G Y' hvc'
  have hX_eq : ((univ \ Y) \ (Y' \ Y)) ∪ ∅ ∪ (Y' \ Y) = univ \ Y := by
    ext x
    simp only [mem_union, mem_sdiff, mem_univ, true_and, Finset.notMem_empty, or_false]
    tauto
  have hXY_eq : ((univ \ Y) \ (Y' \ Y)) ∪ (Y \ Y') = univ \ Y' := by
    ext x
    simp only [mem_union, mem_sdiff, mem_univ, true_and]
    tauto
  have hDne : (Y \ Y').Nonempty := by
    by_contra hDempty
    rw [Finset.not_nonempty_iff_eq_empty, Finset.sdiff_eq_empty_iff_subset] at hDempty
    exact hne (Finset.eq_of_subset_of_card_le hDempty (by omega))
  have hDE_card : (Y' \ Y).card = (Y \ Y').card := by
    have h1 := Finset.card_sdiff_add_card_inter Y Y'
    have h2 := Finset.card_sdiff_add_card_inter Y' Y
    rw [Finset.inter_comm Y' Y] at h2
    omega
  refine ⟨hvc, hcard, Finset.sdiff_subset, Finset.sdiff_subset, hX_eq,
    Finset.disjoint_empty_right _, disjoint_sdiff_self_left, Finset.disjoint_empty_left _,
    ?_, fun _ => hDne, ?_, fun h => by simp at h, by omega⟩
  · rw [hXY_eq]; exact hSafeY'
  · rw [Finset.empty_union]
    exact safe_subset hSafeY' (fun x hx => by
      simp only [mem_sdiff, mem_univ, true_and] at hx ⊢; exact hx.2)

/-- Corollary: any graph with two distinct minimum vertex covers is solvable at capacity `τ`. -/
theorem solvable_of_two_mvcs (G : SimpleGraph V) (τ : ℕ) (Y Y' : Finset V)
    (hvc : IsVC G Y) (hcard : Y.card = τ)
    (hvc' : IsVC G Y') (hcard' : Y'.card = τ) (hne : Y ≠ Y') :
    Solvable G τ :=
  solvable_of_csorbaPartition G τ Y _ _ _ _ _
    (csorbaPartition_of_two_mvcs G τ Y Y' hvc hcard hvc' hcard' hne)

/-- Any vertex cover `Y` crossing both sides of a bipartition `(A, univ \ A)` yields a
`CsorbaPartition` with `X3 = ∅`. -/
theorem csorbaPartition_of_bipartite_cross_mvc (G : SimpleGraph V) (τ : ℕ)
    (A Y : Finset V) (hA : Safe G A) (hB : Safe G (univ \ A))
    (hvc : IsVC G Y) (hcard : Y.card = τ)
    (hYA : (Y ∩ A).Nonempty) (hYB : (Y ∩ (univ \ A)).Nonempty) :
    CsorbaPartition G τ Y ((univ \ Y) ∩ A) ((univ \ Y) ∩ (univ \ A)) ∅
      (Y ∩ A) (Y ∩ (univ \ A)) := by
  refine ⟨hvc, hcard, Finset.inter_subset_left, Finset.inter_subset_left, ?_,
    ?_, Finset.disjoint_empty_right _, Finset.disjoint_empty_right _,
    ?_, fun _ => hYA, ?_, fun _ => hYB, by simp⟩
  · ext x
    simp only [mem_union, mem_inter, mem_sdiff, mem_univ, true_and, Finset.notMem_empty, or_false]
    tauto
  · rw [Finset.disjoint_left]
    intro x hx1 hx2
    rw [mem_inter] at hx1 hx2
    exact (mem_sdiff.mp hx2.2).2 hx1.2
  · exact safe_subset hA (Finset.union_subset Finset.inter_subset_right Finset.inter_subset_right)
  · exact safe_subset hB (Finset.union_subset Finset.inter_subset_right Finset.inter_subset_right)

/-- Corollary: a bipartite graph with a minimum vertex cover intersecting both sides is solvable
at capacity `τ`. -/
theorem solvable_of_bipartite_cross_mvc (G : SimpleGraph V) (τ : ℕ)
    (A Y : Finset V) (hA : Safe G A) (hB : Safe G (univ \ A))
    (hvc : IsVC G Y) (hcard : Y.card = τ)
    (hYA : (Y ∩ A).Nonempty) (hYB : (Y ∩ (univ \ A)).Nonempty) :
    Solvable G τ :=
  solvable_of_csorbaPartition G τ Y _ _ _ _ _
    (csorbaPartition_of_bipartite_cross_mvc G τ A Y hA hB hvc hcard hYA hYB)

/-- Corollary: in any bipartite graph, if some minimum vertex cover `Y` is not independent
(`¬ Safe G Y`), then `Solvable G τ`. -/
theorem solvable_of_bipartite_not_safe_mvc (G : SimpleGraph V) (τ : ℕ) (Y : Finset V)
    (hbip : Bipartite G) (hvc : IsVC G Y) (hcard : Y.card = τ) (hnsafe : ¬ Safe G Y) :
    Solvable G τ := by
  rcases hbip with ⟨A, hA, hB⟩
  unfold Safe at hnsafe
  push Not at hnsafe
  rcases hnsafe with ⟨u, huY, v, hvY, huv⟩
  by_cases huA : u ∈ A
  · have hvnotA : v ∉ A := fun hvA => hA u huA v hvA huv
    exact solvable_of_bipartite_cross_mvc G τ A Y hA hB hvc hcard
      ⟨u, mem_inter.mpr ⟨huY, huA⟩⟩
      ⟨v, mem_inter.mpr ⟨hvY, mem_sdiff.mpr ⟨mem_univ v, hvnotA⟩⟩⟩
  · have huB : u ∈ univ \ A := mem_sdiff.mpr ⟨mem_univ u, huA⟩
    have hvA : v ∈ A := by
      by_contra hvnotA
      exact hB u huB v (mem_sdiff.mpr ⟨mem_univ v, hvnotA⟩) huv
    exact solvable_of_bipartite_cross_mvc G τ A Y hA hB hvc hcard
      ⟨v, mem_inter.mpr ⟨hvY, hvA⟩⟩ ⟨u, mem_inter.mpr ⟨huY, huB⟩⟩

/-! ## Section 3: Forward Direction (`csorbaPartition_of_solvable`) -/

private def stateAt (p : List (Finset V)) (t : ℕ) : State V :=
  exec State.init (p.take t)

private lemma stateAt_succ (p : List (Finset V)) {t : ℕ} (ht : t < p.length) :
    stateAt p (t + 1) = (stateAt p t).move p[t] := by
  unfold stateAt
  rw [List.take_succ_eq_append_getElem ht, exec_append]
  rfl

private lemma stateAt_escL (p : List (Finset V)) :
    ∀ t ≤ p.length, (stateAt p t).escL = decide (t % 2 = 0) := by
  intro t ht
  induction t with
  | zero => simp [stateAt, exec, State.init]
  | succ t ih =>
      have ht' : t < p.length := by omega
      rw [stateAt_succ p ht', State.move_escL, ih (by omega)]
      cases hpar : t % 2 with
      | zero =>
          have : (t + 1) % 2 = 1 := by omega
          simp [this]
      | succ n =>
          have h2 : (t + 1) % 2 = 0 := by omega
          simp [h2]

private lemma stateAt_solves_drop (G : SimpleGraph V) (τ : ℕ) (p : List (Finset V))
    (hp : Plan G τ p) (t : ℕ) :
    ValidFrom G τ State.init (p.take t) ∧ Solves G τ (stateAt p t) (p.drop t) := by
  have h : Solves G τ State.init (p.take t ++ p.drop t) := by
    rw [List.take_append_drop]
    exact hp
  exact (solves_append_iff G τ State.init (p.take t) (p.drop t)).mp h

private lemma stateAt_legal (G : SimpleGraph V) (τ : ℕ) (p : List (Finset V))
    (hp : Plan G τ p) {t : ℕ} (ht : t < p.length) :
    Legal G τ (stateAt p t) p[t] := by
  have hdrop := (stateAt_solves_drop G τ p hp t).2
  rw [List.drop_eq_getElem_cons ht] at hdrop
  exact hdrop.1

private lemma stateAt_length (G : SimpleGraph V) (τ : ℕ) (p : List (Finset V))
    (hp : Plan G τ p) :
    stateAt p p.length = ⟨∅, false⟩ := by
  have hdrop := (stateAt_solves_drop G τ p hp p.length).2
  rw [List.drop_length] at hdrop
  simp only [Solves] at hdrop
  ext <;> simp [hdrop.1, hdrop.2]

private lemma states_nodup_of_min_plan (G : SimpleGraph V) (τ : ℕ) (p : List (Finset V))
    (hp : Plan G τ p) (hmin : ∀ p', Plan G τ p' → p.length ≤ p'.length)
    {i j : ℕ} (hij : i < j) (hj : j ≤ p.length) :
    stateAt p i ≠ stateAt p j := by
  intro heq
  have hi_val := (stateAt_solves_drop G τ p hp i).1
  have hj_sol := (stateAt_solves_drop G τ p hp j).2
  rw [← heq] at hj_sol
  have hp'_sol : Plan G τ (p.take i ++ p.drop j) :=
    (solves_append_iff G τ State.init (p.take i) (p.drop j)).mpr ⟨hi_val, hj_sol⟩
  have hlen : (p.take i ++ p.drop j).length < p.length := by
    simp only [List.length_append, List.length_take, List.length_drop]
    omega
  have := hmin _ hp'_sol
  omega

private lemma stateAt_left_odd_safe (G : SimpleGraph V) (τ : ℕ) (p : List (Finset V))
    (hp : Plan G τ p) {k : ℕ} (hk : 2 * k < p.length) :
    Safe G (stateAt p (2 * k + 1)).left := by
  have hleg := stateAt_legal G τ p hp hk
  have hesc : (stateAt p (2 * k)).escL = true := by
    rw [stateAt_escL p (2 * k) (by omega)]
    simp
  rw [stateAt_succ p hk]
  simpa [State.move, State.here, hesc] using hleg.2.2

private lemma stateAt_right_even_safe (G : SimpleGraph V) (τ : ℕ) (p : List (Finset V))
    (hp : Plan G τ p) :
    ∀ k, 2 * k ≤ p.length → Safe G (univ \ (stateAt p (2 * k)).left)
  | 0, _ => by
      simp [stateAt, exec, State.init, Safe]
  | k + 1, hk => by
      have hk' : 2 * k + 1 < p.length := by omega
      have hleg := stateAt_legal G τ p hp hk'
      have hesc : (stateAt p (2 * k + 1)).escL = false := by
        rw [stateAt_escL p (2 * k + 1) (by omega)]
        simp
      have hsub : univ \ (stateAt p (2 * (k + 1))).left =
          (stateAt p (2 * k + 1)).here \ p[2 * k + 1] := by
        have hs : stateAt p (2 * (k + 1)) = (stateAt p (2 * k + 1)).move p[2 * k + 1] := by
          simpa [Nat.mul_add] using stateAt_succ p hk'
        rw [hs]
        ext x
        simp [State.move, State.here, hesc, mem_sdiff, mem_union, not_or]
      rw [hsub]
      exact hleg.2.2

private lemma stateAt_even_step_parts (G : SimpleGraph V) (τ : ℕ) (p : List (Finset V))
    (hp : Plan G τ p) {t : ℕ} (ht : t < p.length) (heven : t % 2 = 0) :
    let s := stateAt p t
    let s' := stateAt p (t + 1)
    let S := p[t]
    S ⊆ s.left ∧ S.card ≤ τ ∧
    s'.left = s.left \ S ∧
    univ \ s'.left = (univ \ s.left) ∪ S := by
  have hleg := stateAt_legal G τ p hp ht
  have hesc : (stateAt p t).escL = true := by
    rw [stateAt_escL p t (by omega)]
    simp [heven]
  have hsucc := stateAt_succ p ht
  have hsub : p[t] ⊆ (stateAt p t).left := by simpa [State.here, hesc] using hleg.1
  have hleft : (stateAt p (t + 1)).left = (stateAt p t).left \ p[t] := by
    rw [hsucc]; simp [State.move, hesc]
  refine ⟨hsub, hleg.2.1, hleft, ?_⟩
  rw [hleft]
  ext x
  simp only [mem_sdiff, mem_univ, true_and, mem_union]
  constructor
  · intro hx
    by_cases hxl : x ∈ (stateAt p t).left
    · right; by_contra hxS; exact hx ⟨hxl, hxS⟩
    · left; exact hxl
  · rintro (hx | hx)
    · exact fun h => hx h.1
    · exact fun h => h.2 hx

private lemma stateAt_odd_step_parts (G : SimpleGraph V) (τ : ℕ) (p : List (Finset V))
    (hp : Plan G τ p) {t : ℕ} (ht : t < p.length) (hodd : t % 2 = 1) :
    let s := stateAt p t
    let s' := stateAt p (t + 1)
    let S := p[t]
    S ⊆ univ \ s.left ∧ S.card ≤ τ ∧
    s'.left = s.left ∪ S ∧
    univ \ s'.left = (univ \ s.left) \ S := by
  have hleg := stateAt_legal G τ p hp ht
  have hesc : (stateAt p t).escL = false := by
    rw [stateAt_escL p t (by omega)]
    simp [hodd]
  have hsucc := stateAt_succ p ht
  have hsub : p[t] ⊆ univ \ (stateAt p t).left := by simpa [State.here, hesc] using hleg.1
  have hleft : (stateAt p (t + 1)).left = (stateAt p t).left ∪ p[t] := by
    rw [hsucc]; simp [State.move, hesc]
  refine ⟨hsub, hleg.2.1, hleft, ?_⟩
  rw [hleft]
  ext x
  simp only [mem_sdiff, mem_univ, true_and, mem_union, not_or]

/-- **Csorba Theorem 3.1 (`(→)` direction)**: any solvable instance at capacity `τ ≥ 1`
admits a `CsorbaPartition`. -/
theorem csorbaPartition_of_solvable (G : SimpleGraph V) (τ : ℕ)
    (htau : IsTau G τ) (_hτ : 1 ≤ τ) (hsol : Solvable G τ) :
    ∃ Y X1 X2 X3 Y1 Y2, CsorbaPartition G τ Y X1 X2 X3 Y1 Y2 := by
  rcases htau with ⟨⟨Y, hYvc, hYcard⟩, hLeTau⟩
  by_cases hTwo : ∃ Y', IsVC G Y' ∧ Y'.card = τ ∧ Y ≠ Y'
  · rcases hTwo with ⟨Y', hY'vc, hY'card, hne⟩
    exact ⟨Y, _, _, _, _, _, csorbaPartition_of_two_mvcs G τ Y Y' hYvc hYcard hY'vc hY'card hne⟩
  · have hUnique : ∀ K, IsVC G K → K.card ≤ τ → K = Y := by
      intro K hKvc hKcard
      have hKeq : K.card = τ := le_antisymm hKcard (hLeTau K hKvc)
      by_contra hne
      exact hTwo ⟨K, hKvc, hKeq, fun h => hne h.symm⟩
    set X : Finset V := univ \ Y
    by_cases hXempty : X = ∅
    · refine ⟨Y, ∅, ∅, ∅, ∅, ∅, hYvc, hYcard, Finset.empty_subset _, Finset.empty_subset _,
        ?_, Finset.disjoint_empty_left _, Finset.disjoint_empty_left _,
        Finset.disjoint_empty_left _, by simp [Safe], by simp, by simp [Safe], by simp, by simp⟩
      simpa [X] using hXempty.symm
    · have hXne : X.Nonempty := Finset.nonempty_iff_ne_empty.mpr hXempty
      -- Pick a minimum-length plan p
      have hex_len : ∃ n, ∃ p, Plan G τ p ∧ p.length = n := by
        rcases hsol with ⟨p, hp⟩
        exact ⟨p.length, p, hp, rfl⟩
      classical
      let Lmin := Nat.find hex_len
      obtain ⟨p, hp, hplen⟩ := Nat.find_spec hex_len
      have hmin : ∀ p', Plan G τ p' → p.length ≤ p'.length := by
        intro p' hp'
        rw [hplen]
        exact Nat.find_min' hex_len ⟨p', hp', rfl⟩
      have hodd := plan_length_odd G τ p hp
      let m := p.length / 2
      have hpm : p.length = 2 * m + 1 := by omega
      -- Since X is nonempty, τ < |V|, so p.length ≠ 1, hence 1 ≤ m
      have hm_pos : 1 ≤ m := by
        by_contra hm0
        have hm_zero : m = 0 := by omega
        have hp1 : p.length = 1 := by omega
        have hlt0 : 0 < p.length := by omega
        have h0 := stateAt_even_step_parts G τ p hp hlt0 (by simp)
        have hL1 : (stateAt p 1).left = ∅ := by
          have := stateAt_length G τ p hp
          rw [hp1] at this
          rw [this]
        have hL0 : (stateAt p 0).left = univ := by simp [stateAt, exec, State.init]
        have hS0_sub : (stateAt p 0).left ⊆ p[0] := by
          intro x hx
          by_contra hxS
          have : x ∈ (stateAt p 1).left := by rw [h0.2.2.1]; exact mem_sdiff.mpr ⟨hx, hxS⟩
          rw [hL1] at this
          simp at this
        rw [hL0] at hS0_sub
        have hVle : Fintype.card V ≤ τ := by
          calc Fintype.card V = (univ : Finset V).card := (Finset.card_univ).symm
            _ ≤ p[0].card := Finset.card_le_card hS0_sub
            _ ≤ τ := h0.2.1
        have hXcard : X.card = Fintype.card V - τ := by
          rw [Finset.card_sdiff_of_subset (subset_univ Y), Finset.card_univ, hYcard]
        have hXpos := Finset.card_pos.mpr hXne
        omega
      -- At t = 2 * m, R_{2m} is safe and L_{2m} ⊆ p[2m] has size ≤ τ, so L_{2m} = Y
      have hL2m_eq : (stateAt p (2 * m)).left = Y := by
        have h2m_lt : 2 * m < p.length := by omega
        have h2m := stateAt_even_step_parts G τ p hp h2m_lt (by omega)
        have hL2m1 : (stateAt p (2 * m + 1)).left = ∅ := by
          have := stateAt_length G τ p hp
          rw [hpm] at this
          rw [this]
        have hL2m_sub : (stateAt p (2 * m)).left ⊆ p[2 * m] := by
          intro x hx
          by_contra hxS
          have : x ∈ (stateAt p (2 * m + 1)).left := by
            rw [h2m.2.2.1]; exact mem_sdiff.mpr ⟨hx, hxS⟩
          rw [hL2m1] at this
          simp at this
        have hcard2m : (stateAt p (2 * m)).left.card ≤ τ :=
          (Finset.card_le_card hL2m_sub).trans h2m.2.1
        have hvc2m : IsVC G (stateAt p (2 * m)).left :=
          isVC_of_safe_compl (stateAt_right_even_safe G τ p hp m (by omega))
        exact hUnique _ hvc2m hcard2m
      have hDisj2m : Disjoint Y (univ \ (stateAt p (2 * m)).left) := by
        rw [hL2m_eq]
        exact disjoint_sdiff_self_right
      -- Pick the least r with 1 ≤ r ≤ m and Disjoint Y R_{2r}
      have hex_r : ∃ k, 1 ≤ k ∧ k ≤ m ∧ Disjoint Y (univ \ (stateAt p (2 * k)).left) :=
        ⟨m, hm_pos, le_rfl, hDisj2m⟩
      let r := Nat.find hex_r
      have hr_spec := Nat.find_spec hex_r
      have hr_pos : 1 ≤ r := hr_spec.1
      have hr_le : r ≤ m := hr_spec.2.1
      have hr_disj : Disjoint Y (univ \ (stateAt p (2 * r)).left) := hr_spec.2.2
      have hr_min : ∀ k, 1 ≤ k → k < r → ¬ Disjoint Y (univ \ (stateAt p (2 * k)).left) := by
        intro k hk1 hkr hdisj
        exact Nat.find_min hex_r hkr ⟨hk1, by omega, hdisj⟩
      -- Set q = r - 1 so 2*r - 2 = 2*q, 2*r - 1 = 2*q + 1, 2*r = 2*q + 2
      let q := r - 1
      have hr_eq : r = q + 1 := by omega
      have h2q_lt : 2 * q < p.length := by omega
      have h2q1_lt : 2 * q + 1 < p.length := by omega
      have h2q2_le : 2 * q + 2 ≤ p.length := by omega
      have hstep_even := stateAt_even_step_parts G τ p hp h2q_lt (by omega)
      have hstep_odd := stateAt_odd_step_parts G τ p hp h2q1_lt (by omega)
      let L2q := (stateAt p (2 * q)).left
      let R2q := univ \ L2q
      let S2q := p[2 * q]
      let L2q1 := (stateAt p (2 * q + 1)).left
      let R2q1 := univ \ L2q1
      let S2q1 := p[2 * q + 1]
      let L2q2 := (stateAt p (2 * q + 2)).left
      let R2q2 := univ \ L2q2
      have hr_disj' : Disjoint Y R2q2 := by simpa [R2q2, L2q2, hr_eq, Nat.mul_add] using hr_disj
      have hSafeR2q : Safe G R2q := stateAt_right_even_safe G τ p hp q (by omega)
      have hSafeL2q1 : Safe G L2q1 := stateAt_left_odd_safe G τ p hp h2q_lt
      -- Y1.Nonempty when X1 = X ∩ R2q is nonempty (via minimality of r)
      have hNE1_common : (X ∩ R2q).Nonempty → (Y ∩ R2q).Nonempty := by
        intro ⟨x, hx⟩
        have hq_pos : 1 ≤ q := by
          by_contra hq0
          have hqzero : q = 0 := by omega
          have hL0 : L2q = univ := by simp [L2q, hqzero, stateAt, exec, State.init]
          have hR0 : R2q = ∅ := by simp [R2q, hL0]
          rw [hR0, Finset.inter_empty] at hx
          simp at hx
        have hnd := hr_min q hq_pos (by omega)
        rw [Finset.not_disjoint_iff] at hnd
        rcases hnd with ⟨y, hyY, hyR⟩
        exact ⟨y, mem_inter.mpr ⟨hyY, hyR⟩⟩
      -- Disjointness and partition of R2q, S2q, L2q1
      have hRSL_disj1 : Disjoint R2q S2q :=
        Finset.disjoint_of_subset_right hstep_even.1 disjoint_sdiff_self_left
      have hRSL_disj2 : Disjoint R2q L2q1 := by
        change Disjoint R2q (stateAt p (2 * q + 1)).left
        rw [hstep_even.2.2.1]
        exact Finset.disjoint_of_subset_right Finset.sdiff_subset disjoint_sdiff_self_left
      have hRSL_disj3 : Disjoint S2q L2q1 := by
        change Disjoint S2q (stateAt p (2 * q + 1)).left
        rw [hstep_even.2.2.1]
        exact disjoint_sdiff_self_right
      have hRSL_univ : R2q ∪ L2q1 ∪ S2q = univ := by
        ext x
        simp only [mem_union, mem_univ, iff_true, R2q, L2q1, hstep_even.2.2.1, mem_sdiff]
        tauto
      by_cases hCaseA : (Y ∩ L2q1).Nonempty
      · -- Case A: (Y ∩ L_{2r-1}).Nonempty
        refine ⟨Y, X ∩ R2q, X ∩ L2q1, X ∩ S2q, Y ∩ R2q, Y ∩ L2q1,
          hYvc, hYcard, Finset.inter_subset_left, Finset.inter_subset_left, ?_, ?_, ?_, ?_,
          ?_, hNE1_common, ?_, fun _ => hCaseA, ?_⟩
        · ext x
          simp only [mem_union, mem_inter]
          constructor
          · rintro ((⟨hxX, _⟩ | ⟨hxX, _⟩) | ⟨hxX, _⟩) <;> exact hxX
          · intro hxX
            have hxu : x ∈ R2q ∪ L2q1 ∪ S2q := by rw [hRSL_univ]; exact mem_univ x
            rcases mem_union.mp hxu with hxRL | hxS
            · rcases mem_union.mp hxRL with hxR | hxL
              · exact Or.inl (Or.inl ⟨hxX, hxR⟩)
              · exact Or.inl (Or.inr ⟨hxX, hxL⟩)
            · exact Or.inr ⟨hxX, hxS⟩
        · exact disjoint_mono Finset.inter_subset_right Finset.inter_subset_right hRSL_disj2
        · exact disjoint_mono Finset.inter_subset_right Finset.inter_subset_right hRSL_disj1
        · exact disjoint_mono Finset.inter_subset_right Finset.inter_subset_right hRSL_disj3.symm
        · have hXY1 : (X ∩ R2q) ∪ (Y ∩ R2q) = R2q := by
            ext x; simp only [X, mem_union, mem_inter, mem_sdiff, mem_univ, true_and]; tauto
          rw [hXY1]; exact hSafeR2q
        · have hXY2 : (X ∩ L2q1) ∪ (Y ∩ L2q1) = L2q1 := by
            ext x; simp only [X, mem_union, mem_inter, mem_sdiff, mem_univ, true_and]; tauto
          rw [hXY2]; exact hSafeL2q1
        · -- |X ∩ S2q| + |Y ∩ S2q| = |S2q| ≤ τ = |Y| = |Y ∩ R2q| + |Y ∩ L2q1| + |Y ∩ S2q|
          have hS_split : (X ∩ S2q).card + (Y ∩ S2q).card = S2q.card := by
            have hd : Disjoint (X ∩ S2q) (Y ∩ S2q) :=
              disjoint_mono Finset.inter_subset_left Finset.inter_subset_left Finset.sdiff_disjoint
            rw [← Finset.card_union_of_disjoint hd]
            congr 1
            ext x; simp only [X, mem_union, mem_inter, mem_sdiff, mem_univ, true_and]; tauto
          have hY_split : (Y ∩ R2q).card + (Y ∩ L2q1).card + (Y ∩ S2q).card = Y.card := by
            have hd12 : Disjoint (Y ∩ R2q) (Y ∩ L2q1) :=
              disjoint_mono Finset.inter_subset_right Finset.inter_subset_right hRSL_disj2
            have hd123 : Disjoint ((Y ∩ R2q) ∪ (Y ∩ L2q1)) (Y ∩ S2q) := by
              rw [Finset.disjoint_union_left]
              exact ⟨disjoint_mono Finset.inter_subset_right Finset.inter_subset_right hRSL_disj1,
                     disjoint_mono Finset.inter_subset_right Finset.inter_subset_right hRSL_disj3.symm⟩
            rw [← Finset.card_union_of_disjoint hd12, ← Finset.card_union_of_disjoint hd123]
            congr 1
            ext x
            simp only [mem_union, mem_inter]
            constructor
            · rintro ((⟨hyY, _⟩ | ⟨hyY, _⟩) | ⟨hyY, _⟩) <;> exact hyY
            · intro hyY
              have hxu : x ∈ R2q ∪ L2q1 ∪ S2q := by rw [hRSL_univ]; exact mem_univ x
              rcases mem_union.mp hxu with hxRL | hxS
              · rcases mem_union.mp hxRL with hxR | hxL
                · exact Or.inl (Or.inl ⟨hyY, hxR⟩)
                · exact Or.inl (Or.inr ⟨hyY, hxL⟩)
              · exact Or.inr ⟨hyY, hxS⟩
          have hS_le : S2q.card ≤ τ := hstep_even.2.1
          omega
      · -- Case B: Disjoint Y L_{2r-1}
        have hdisj_YL2q1 : Disjoint Y L2q1 := by
          rw [Finset.disjoint_left]
          intro y hyY hyL
          exact hCaseA ⟨y, mem_inter.mpr ⟨hyY, hyL⟩⟩
        -- Since Disjoint Y R2q2, Y ⊆ L2q2 = L2q1 ∪ S2q1, and Disjoint Y L2q1, so Y ⊆ S2q1
        have hY_sub_L2q2 : Y ⊆ L2q2 := by
          intro y hyY
          by_contra hyL
          exact Finset.disjoint_left.mp hr_disj' hyY (mem_sdiff.mpr ⟨mem_univ y, hyL⟩)
        have hY_sub_S2q1 : Y ⊆ S2q1 := by
          intro y hyY
          have hy2 : y ∈ (stateAt p (2 * q + 1 + 1)).left := hY_sub_L2q2 hyY
          rw [hstep_odd.2.2.1, mem_union] at hy2
          rcases hy2 with hyL1 | hyS
          · exact absurd hyL1 (Finset.disjoint_left.mp hdisj_YL2q1 hyY)
          · exact hyS
        have hS2q1_eq_Y : S2q1 = Y :=
          (Finset.eq_of_subset_of_card_le hY_sub_S2q1 (by rw [hYcard]; exact hstep_odd.2.1)).symm
        have hL2q2_eq : L2q2 = L2q1 ∪ Y := by
          change (stateAt p (2 * q + 1 + 1)).left = L2q1 ∪ Y
          rw [hstep_odd.2.2.1]
          exact congrArg (L2q1 ∪ ·) hS2q1_eq_Y
        have hR2q2_eq : R2q2 = (R2q ∪ S2q) \ Y := by
          have hR2q1_eq : R2q1 = R2q ∪ S2q := hstep_even.2.2.2
          change univ \ (stateAt p (2 * q + 1 + 1)).left = (R2q ∪ S2q) \ Y
          rw [hstep_odd.2.2.2, show p[2 * q + 1] = Y from hS2q1_eq_Y]
          change R2q1 \ Y = (R2q ∪ S2q) \ Y
          rw [hR2q1_eq]
        -- Step 2q + 2: forward crossing from s_{2q+2} to s_{2q+3}
        have h2q2_lt : 2 * q + 2 < p.length := by omega
        have hstep_even2 := stateAt_even_step_parts G τ p hp h2q2_lt (by omega)
        let S2q2 := p[2 * q + 2]
        let L2q3 := (stateAt p (2 * q + 3)).left
        have hSafeL2q3 : Safe G L2q3 := by
          simpa [L2q3, Nat.mul_add] using
            stateAt_left_odd_safe G τ p hp (show 2 * (q + 1) < p.length by omega)
        -- Y2 = Y ∩ L2q3 must be nonempty (else S2q2 = Y, forcing s_{2q+3} = s_{2q+1})
        have hY2_ne : (Y ∩ L2q3).Nonempty := by
          by_contra hY2_empty
          have hdisj_YL2q3 : Disjoint Y L2q3 := by
            rw [Finset.disjoint_left]
            intro y hyY hyL
            exact hY2_empty ⟨y, mem_inter.mpr ⟨hyY, hyL⟩⟩
          have hY_sub_S2q2 : Y ⊆ S2q2 := by
            intro y hyY
            by_contra hyS
            have : y ∈ L2q3 := by
              change y ∈ (stateAt p (2 * q + 2 + 1)).left
              rw [hstep_even2.2.2.1]
              exact mem_sdiff.mpr ⟨hY_sub_L2q2 hyY, hyS⟩
            exact Finset.disjoint_left.mp hdisj_YL2q3 hyY this
          have hS2q2_eq_Y : S2q2 = Y :=
            (Finset.eq_of_subset_of_card_le hY_sub_S2q2 (by rw [hYcard]; exact hstep_even2.2.1)).symm
          have hL2q3_eq : L2q3 = L2q1 := by
            change (stateAt p (2 * q + 2 + 1)).left = L2q1
            rw [hstep_even2.2.2.1, show p[2 * q + 2] = Y from hS2q2_eq_Y]
            change L2q2 \ Y = L2q1
            rw [hL2q2_eq]
            exact Finset.union_sdiff_cancel_right hdisj_YL2q1.symm
          have heq_states : stateAt p (2 * q + 1) = stateAt p (2 * q + 3) := by
            ext1
            · exact hL2q3_eq.symm
            · have he1 := stateAt_escL p (2 * q + 1) (by omega)
              have he2 := stateAt_escL p (2 * q + 3) (by omega)
              rw [he1, he2]
              have hm1 : (2 * q + 1) % 2 = 1 := by omega
              have hm2 : (2 * q + 3) % 2 = 1 := by omega
              simp [hm1, hm2]
          exact states_nodup_of_min_plan G τ p hp hmin (by omega) (by omega) heq_states
        -- Define X1, X2, X3a, X3b, X3, Y1, Y2
        let X1 := X ∩ R2q
        let X3a := X ∩ S2q
        let X2 := X ∩ L2q3
        let X3b := X ∩ S2q2
        let X3 := X3a ∪ X3b
        -- X1 ∪ X3a = X ∩ R2q2
        have hX_R2q2 : X ∩ R2q2 = X1 ∪ X3a := by
          rw [hR2q2_eq]
          ext x
          simp only [X, X1, X3a, mem_inter, mem_sdiff, mem_univ, true_and, mem_union]
          constructor
          · rintro ⟨hxY, (hxR | hxS), _⟩
            · exact Or.inl ⟨hxY, hxR⟩
            · exact Or.inr ⟨hxY, hxS⟩
          · rintro (⟨hxY, hxR⟩ | ⟨hxY, hxS⟩)
            · exact ⟨hxY, Or.inl hxR, hxY⟩
            · exact ⟨hxY, Or.inr hxS, hxY⟩
        -- X2 ∪ X3b = X ∩ L2q2
        have hX_L2q2 : X ∩ L2q2 = X2 ∪ X3b := by
          have hL2q2_part : L2q2 = L2q3 ∪ S2q2 := by
            change L2q2 = (stateAt p (2 * q + 2 + 1)).left ∪ S2q2
            rw [hstep_even2.2.2.1]
            exact (Finset.sdiff_union_self_eq_union.trans
              (Finset.union_eq_left.mpr hstep_even2.1)).symm
          rw [hL2q2_part]
          exact Finset.inter_union_distrib_left X L2q3 S2q2
        -- Pairwise disjointness of R2q2 and L2q2 gives disjointness between (X1, X3a) and (X2, X3b)
        have hD_RL2q2 : Disjoint R2q2 L2q2 := disjoint_sdiff_self_left
        have hD_X1_X2 : Disjoint X1 X2 := by
          refine disjoint_mono ?_ ?_ hD_RL2q2
          · intro x hx; exact (mem_inter.mp (hX_R2q2 ▸ mem_union_left _ hx)).2
          · intro x hx; exact (mem_inter.mp (hX_L2q2 ▸ mem_union_left _ hx)).2
        have hD_X1_X3b : Disjoint X1 X3b := by
          refine disjoint_mono ?_ ?_ hD_RL2q2
          · intro x hx; exact (mem_inter.mp (hX_R2q2 ▸ mem_union_left _ hx)).2
          · intro x hx; exact (mem_inter.mp (hX_L2q2 ▸ mem_union_right _ hx)).2
        have hD_X3a_X2 : Disjoint X3a X2 := by
          refine disjoint_mono ?_ ?_ hD_RL2q2
          · intro x hx; exact (mem_inter.mp (hX_R2q2 ▸ mem_union_right _ hx)).2
          · intro x hx; exact (mem_inter.mp (hX_L2q2 ▸ mem_union_left _ hx)).2
        have hD_X1_X3a : Disjoint X1 X3a :=
          disjoint_mono Finset.inter_subset_right Finset.inter_subset_right hRSL_disj1
        have hD_X2_X3b : Disjoint X2 X3b := by
          refine disjoint_mono Finset.inter_subset_right Finset.inter_subset_right ?_
          change Disjoint (stateAt p (2 * q + 2 + 1)).left S2q2
          rw [hstep_even2.2.2.1]
          exact disjoint_sdiff_self_left
        have hD_X3a_X3b : Disjoint X3a X3b := by
          refine disjoint_mono ?_ ?_ hD_RL2q2
          · intro x hx; exact (mem_inter.mp (hX_R2q2 ▸ mem_union_right _ hx)).2
          · intro x hx; exact (mem_inter.mp (hX_L2q2 ▸ mem_union_right _ hx)).2
        refine ⟨Y, X1, X2, X3, Y ∩ R2q, Y ∩ L2q3,
          hYvc, hYcard, Finset.inter_subset_left, Finset.inter_subset_left, ?_, ?_, ?_, ?_,
          ?_, hNE1_common, ?_, fun _ => hY2_ne, ?_⟩
        · have hX_eq : (X ∩ R2q2) ∪ (X ∩ L2q2) = X := by
            rw [← Finset.inter_union_distrib_left]
            have hRL : R2q2 ∪ L2q2 = univ := by simp [R2q2]
            rw [hRL, Finset.inter_univ]
          change X1 ∪ X2 ∪ X3 = X
          rw [← hX_eq, hX_R2q2, hX_L2q2]
          dsimp only [X3]
          ac_rfl
        · exact hD_X1_X2
        · rw [Finset.disjoint_union_right]; exact ⟨hD_X1_X3a, hD_X1_X3b⟩
        · rw [Finset.disjoint_union_right]; exact ⟨hD_X3a_X2.symm, hD_X2_X3b⟩
        · have hXY1 : X1 ∪ (Y ∩ R2q) = R2q := sdiff_inter_union_inter Y R2q
          rw [hXY1]; exact hSafeR2q
        · have hXY2 : X2 ∪ (Y ∩ L2q3) = L2q3 := sdiff_inter_union_inter Y L2q3
          rw [hXY2]; exact hSafeL2q3
        · -- Bound |X3a| ≤ |Y ∩ R2q| and |X3b| ≤ |Y ∩ L2q3|
          have hY_sub_R2q1 : Y ⊆ R2q ∪ S2q := by
            rw [← hstep_even.2.2.2, ← hS2q1_eq_Y]
            exact hstep_odd.1
          have hX3a_le : X3a.card ≤ (Y ∩ R2q).card := by
            have hS_split : X3a.card + (Y ∩ S2q).card = S2q.card := by
              have hd : Disjoint X3a (Y ∩ S2q) :=
                disjoint_mono Finset.inter_subset_left Finset.inter_subset_left Finset.sdiff_disjoint
              rw [← Finset.card_union_of_disjoint hd, sdiff_inter_union_inter]
            have hY_split : (Y ∩ R2q).card + (Y ∩ S2q).card = Y.card := by
              have hd : Disjoint (Y ∩ R2q) (Y ∩ S2q) :=
                disjoint_mono Finset.inter_subset_right Finset.inter_subset_right hRSL_disj1
              rw [← Finset.card_union_of_disjoint hd]
              congr 1
              ext x
              simp only [mem_union, mem_inter]
              constructor
              · rintro (⟨hyY, _⟩ | ⟨hyY, _⟩) <;> exact hyY
              · intro hyY
                rcases mem_union.mp (hY_sub_R2q1 hyY) with hxR | hxS
                · exact Or.inl ⟨hyY, hxR⟩
                · exact Or.inr ⟨hyY, hxS⟩
            have hS_le : S2q.card ≤ Y.card := hYcard.symm ▸ hstep_even.2.1
            exact Nat.le_of_add_le_add_right (by rw [hS_split, hY_split]; exact hS_le)
          have hX3b_le : X3b.card ≤ (Y ∩ L2q3).card := by
            have hS_split : X3b.card + (Y ∩ S2q2).card = S2q2.card := by
              have hd : Disjoint X3b (Y ∩ S2q2) :=
                disjoint_mono Finset.inter_subset_left Finset.inter_subset_left Finset.sdiff_disjoint
              rw [← Finset.card_union_of_disjoint hd, sdiff_inter_union_inter]
            have hY_split : (Y ∩ L2q3).card + (Y ∩ S2q2).card = Y.card := by
              have hd : Disjoint (Y ∩ L2q3) (Y ∩ S2q2) := by
                refine disjoint_mono Finset.inter_subset_right Finset.inter_subset_right ?_
                change Disjoint (stateAt p (2 * q + 2 + 1)).left S2q2
                rw [hstep_even2.2.2.1]
                exact disjoint_sdiff_self_left
              rw [← Finset.card_union_of_disjoint hd]
              congr 1
              ext x
              simp only [mem_union, mem_inter]
              constructor
              · rintro (⟨hyY, _⟩ | ⟨hyY, _⟩) <;> exact hyY
              · intro hyY
                by_cases hxS : x ∈ S2q2
                · exact Or.inr ⟨hyY, hxS⟩
                · left
                  refine ⟨hyY, ?_⟩
                  change x ∈ (stateAt p (2 * q + 2 + 1)).left
                  rw [hstep_even2.2.2.1]
                  exact mem_sdiff.mpr ⟨hY_sub_L2q2 hyY, hxS⟩
            have hS_le : S2q2.card ≤ Y.card := hYcard.symm ▸ hstep_even2.2.1
            exact Nat.le_of_add_le_add_right (by rw [hS_split, hY_split]; exact hS_le)
          change (X3a ∪ X3b).card ≤ (Y ∩ R2q).card + (Y ∩ L2q3).card
          rw [Finset.card_union_of_disjoint hD_X3a_X3b]
          exact Nat.add_le_add hX3a_le hX3b_le

/-! ## Section 4: Main Theorem 3.1 & Unique-Independent-MVC Bipartite Reduction -/

/-- **Csorba-Hurkens-Woeginger Theorem 3.1**: for all `G` and all `τ ≥ 1`, `G` is solvable at
capacity `τ` iff `G` admits a `CsorbaPartition`. -/
theorem csorba_theorem_3_1 (G : SimpleGraph V) (τ : ℕ)
    (htau : IsTau G τ) (hτ : 1 ≤ τ) :
    Solvable G τ ↔ ∃ Y X1 X2 X3 Y1 Y2, CsorbaPartition G τ Y X1 X2 X3 Y1 Y2 :=
  ⟨csorbaPartition_of_solvable G τ htau hτ,
   fun ⟨Y, X1, X2, X3, Y1, Y2, hp⟩ => solvable_of_csorbaPartition G τ Y X1 X2 X3 Y1 Y2 hp⟩

/-- **Strict Hall Condition for Unique Independent MVC**: if `Y` is the unique minimum vertex
cover of `G` and `Y` is independent, then every nonempty `S ⊆ Y` satisfies `|S| < |N(S)|`. -/
theorem unique_mvc_strict_hall (G : SimpleGraph V) [DecidableRel G.Adj] (τ : ℕ) (Y : Finset V)
    (htau : IsTau G τ) (hYvc : IsVC G Y) (hYcard : Y.card = τ)
    (hUnique : ∀ K, IsVC G K → K.card = τ → K = Y)
    (hYsafe : Safe G Y) :
    ∀ S ⊆ Y, S.Nonempty → S.card < ((univ \ Y).filter (fun x => ∃ y ∈ S, G.Adj y x)).card := by
  intro S hSY hSne
  let N_S := (univ \ Y).filter (fun x => ∃ y ∈ S, G.Adj y x)
  change S.card < N_S.card
  let K := (Y \ S) ∪ N_S
  have hKvc : IsVC G K := by
    intro u v huv
    rcases hYvc u v huv with huY | hvY
    · have hvnotY : v ∉ Y := fun hvY => hYsafe u huY v hvY huv
      have hvX : v ∈ univ \ Y := mem_sdiff.mpr ⟨mem_univ v, hvnotY⟩
      by_cases huS : u ∈ S
      · exact Or.inr (mem_union_right _ (mem_filter.mpr ⟨hvX, ⟨u, huS, huv⟩⟩))
      · exact Or.inl (mem_union_left _ (mem_sdiff.mpr ⟨huY, huS⟩))
    · have hunotY : u ∉ Y := fun huY => hYsafe u huY v hvY huv
      have huX : u ∈ univ \ Y := mem_sdiff.mpr ⟨mem_univ u, hunotY⟩
      by_cases hvS : v ∈ S
      · exact Or.inl (mem_union_right _ (mem_filter.mpr ⟨huX, ⟨v, hvS, huv.symm⟩⟩))
      · exact Or.inr (mem_union_left _ (mem_sdiff.mpr ⟨hvY, hvS⟩))
  have hdisj : Disjoint (Y \ S) N_S := by
    rw [Finset.disjoint_left]
    intro x hx1 hx2
    have hxN := (mem_filter.mp hx2).1
    exact (mem_sdiff.mp hxN).2 (mem_sdiff.mp hx1).1
  have hKcard : K.card = τ - S.card + N_S.card := by
    rw [Finset.card_union_of_disjoint hdisj, Finset.card_sdiff_of_subset hSY, hYcard]
  have hSleτ : S.card ≤ τ := hYcard ▸ Finset.card_le_card hSY
  have hKge : τ ≤ K.card := htau.2 K hKvc
  by_contra hle
  have hNeq : N_S.card = S.card := by omega
  have hKeqτ : K.card = τ := by omega
  have hKeqY : K = Y := hUnique K hKvc hKeqτ
  rcases hSne with ⟨s, hsS⟩
  have hsK : s ∈ K := hKeqY.symm ▸ hSY hsS
  rcases mem_union.mp hsK with hsYS | hsN
  · exact (mem_sdiff.mp hsYS).2 hsS
  · exact (mem_sdiff.mp (mem_filter.mp hsN).1).2 (hSY hsS)

/-- **Csorba Section 7.2 Reduction (Unique Independent MVC)**: under a unique independent MVC
`Y`, `(G, τ)` is solvable iff there exist nonempty `Y1, Y2 ⊆ Y` with
`|N(Y1) ∩ N(Y2)| ≤ |Y1| + |Y2|`. -/
theorem csorba_unique_independent_mvc_iff (G : SimpleGraph V) [DecidableRel G.Adj]
    (τ : ℕ) (Y : Finset V)
    (htau : IsTau G τ) (hτ : 1 ≤ τ) (hYvc : IsVC G Y) (hYcard : Y.card = τ)
    (hUnique : ∀ K, IsVC G K → K.card = τ → K = Y)
    (hYsafe : Safe G Y) :
    Solvable G τ ↔
      ∃ Y1 ⊆ Y, ∃ Y2 ⊆ Y, Y1.Nonempty ∧ Y2.Nonempty ∧
        (((univ \ Y).filter (fun x => ∃ y ∈ Y1, G.Adj y x)) ∩
         ((univ \ Y).filter (fun x => ∃ y ∈ Y2, G.Adj y x))).card ≤ Y1.card + Y2.card := by
  let N : Finset V → Finset V := fun S => (univ \ Y).filter (fun x => ∃ y ∈ S, G.Adj y x)
  have hHall := unique_mvc_strict_hall G τ Y htau hYvc hYcard hUnique hYsafe
  have hXne : (univ \ Y).Nonempty := by
    have hYne : Y.Nonempty := Finset.card_pos.mp (by omega)
    have hgt := hHall Y Subset.rfl hYne
    exact Finset.card_pos.mp (lt_of_le_of_lt (Nat.zero_le _)
      (lt_of_lt_of_le hgt (Finset.card_le_card (Finset.filter_subset _ _))))
  constructor
  · intro hsol
    obtain ⟨Y', X1, X2, X3, Y1, Y2, hp⟩ := csorbaPartition_of_solvable G τ htau hτ hsol
    rcases hp with ⟨hY'vc, hY'card, hY1, hY2, hXpart, hD12, hD13, hD23,
      hSafe1, hNE1, hSafe2, hNE2, hX3card⟩
    have hY'eq : Y' = Y := hUnique Y' hY'vc hY'card
    rw [hY'eq] at hY1 hY2 hXpart
    have hY1ne : Y1.Nonempty := by
      by_contra hY1e
      rw [Finset.not_nonempty_iff_eq_empty] at hY1e
      have hX1e : X1 = ∅ := by
        by_contra hX1ne
        exact absurd hY1e (Finset.nonempty_iff_ne_empty.mp
          (hNE1 (Finset.nonempty_iff_ne_empty.mpr hX1ne)))
      have hY2ne : Y2.Nonempty := by
        by_contra hY2e
        rw [Finset.not_nonempty_iff_eq_empty] at hY2e
        have hX2e : X2 = ∅ := by
          by_contra hX2ne
          exact absurd hY2e (Finset.nonempty_iff_ne_empty.mp
            (hNE2 (Finset.nonempty_iff_ne_empty.mpr hX2ne)))
        have hX3e : X3 = ∅ := by simpa [hY1e, hY2e] using hX3card
        rw [hX1e, hX2e, hX3e, union_empty, union_empty] at hXpart
        exact hXne.ne_empty hXpart.symm
      have hN2_sub : N Y2 ⊆ X3 := by
        intro x hx
        have hx_mem := (mem_filter.mp hx).1
        rw [← hXpart, hX1e, empty_union, mem_union] at hx_mem
        rcases hx_mem with hx2 | hx3
        · rcases (mem_filter.mp hx).2 with ⟨y, hy2, hadj⟩
          exfalso
          exact hSafe2 y (mem_union_right _ hy2) x (mem_union_left _ hx2) hadj
        · exact hx3
      have hle : (N Y2).card ≤ Y2.card := by
        have h1 := (Finset.card_le_card hN2_sub).trans hX3card
        rw [hY1e, Finset.card_empty, zero_add] at h1
        exact h1
      have hlt : Y2.card < (N Y2).card := hHall Y2 hY2 hY2ne
      omega
    have hY2ne : Y2.Nonempty := by
      by_contra hY2e
      rw [Finset.not_nonempty_iff_eq_empty] at hY2e
      have hX2e : X2 = ∅ := by
        by_contra hX2ne
        exact absurd hY2e (Finset.nonempty_iff_ne_empty.mp
          (hNE2 (Finset.nonempty_iff_ne_empty.mpr hX2ne)))
      have hN1_sub : N Y1 ⊆ X3 := by
        intro x hx
        have hx_mem := (mem_filter.mp hx).1
        rw [← hXpart, hX2e, union_empty, mem_union] at hx_mem
        rcases hx_mem with hx1 | hx3
        · rcases (mem_filter.mp hx).2 with ⟨y, hy1, hadj⟩
          exfalso
          exact hSafe1 y (mem_union_right _ hy1) x (mem_union_left _ hx1) hadj
        · exact hx3
      have hle : (N Y1).card ≤ Y1.card := by
        have h1 := (Finset.card_le_card hN1_sub).trans hX3card
        rw [hY2e, Finset.card_empty, add_zero] at h1
        exact h1
      have hlt : Y1.card < (N Y1).card := hHall Y1 hY1 hY1ne
      omega
    have hN12_sub : N Y1 ∩ N Y2 ⊆ X3 := by
      intro x hx
      rw [mem_inter] at hx
      have hxX : x ∈ X1 ∪ X2 ∪ X3 := by rw [hXpart]; exact (mem_filter.mp hx.1).1
      rcases mem_union.mp hxX with hx12 | hx3
      · rcases mem_union.mp hx12 with hx1 | hx2
        · rcases (mem_filter.mp hx.1).2 with ⟨y, hy1, hadj⟩
          exfalso
          exact hSafe1 y (mem_union_right _ hy1) x (mem_union_left _ hx1) hadj
        · rcases (mem_filter.mp hx.2).2 with ⟨y, hy2, hadj⟩
          exfalso
          exact hSafe2 y (mem_union_right _ hy2) x (mem_union_left _ hx2) hadj
      · exact hx3
    exact ⟨Y1, hY1, Y2, hY2, hY1ne, hY2ne, (Finset.card_le_card hN12_sub).trans hX3card⟩
  · rintro ⟨Y1, hY1, Y2, hY2, hY1ne, hY2ne, hle⟩
    have hSafeX : Safe G (univ \ Y) := edgeless_satellites G Y hYvc
    let X1 := (univ \ Y) \ N Y1
    let X3 := N Y1 ∩ N Y2
    let X2 := N Y1 \ N Y2
    have hsafe_compl_N : ∀ {S : Finset V}, S ⊆ Y → Safe G (((univ \ Y) \ N S) ∪ S) := by
      intro S hSY u hu v hv huv
      rcases mem_union.mp hu with huX | huS <;> rcases mem_union.mp hv with hvX | hvS
      · exact hSafeX u (Finset.sdiff_subset huX) v (Finset.sdiff_subset hvX) huv
      · exact (mem_sdiff.mp huX).2 (mem_filter.mpr ⟨Finset.sdiff_subset huX, ⟨v, hvS, huv.symm⟩⟩)
      · exact (mem_sdiff.mp hvX).2 (mem_filter.mpr ⟨Finset.sdiff_subset hvX, ⟨u, huS, huv⟩⟩)
      · exact hYsafe u (hSY huS) v (hSY hvS) huv
    have hX2_sub : X2 ⊆ (univ \ Y) \ N Y2 := by
      intro x hx
      rw [mem_sdiff] at hx ⊢
      exact ⟨(mem_filter.mp hx.1).1, hx.2⟩
    have hSafe1 : Safe G (X1 ∪ Y1) := hsafe_compl_N hY1
    have hSafe2 : Safe G (X2 ∪ Y2) :=
      safe_subset (hsafe_compl_N hY2) (Finset.union_subset (hX2_sub.trans Finset.subset_union_left)
        Finset.subset_union_right)
    have hXpart : X1 ∪ X2 ∪ X3 = univ \ Y := by
      ext x
      simp only [X1, X2, X3, N, mem_union, mem_inter, mem_sdiff, mem_filter]
      tauto
    have hD12 : Disjoint X1 X2 := by
      rw [Finset.disjoint_left]; intro x hx1 hx2
      exact (mem_sdiff.mp hx1).2 (mem_sdiff.mp hx2).1
    have hD13 : Disjoint X1 X3 := by
      rw [Finset.disjoint_left]; intro x hx1 hx3
      exact (mem_sdiff.mp hx1).2 (mem_inter.mp hx3).1
    have hD23 : Disjoint X2 X3 := by
      rw [Finset.disjoint_left]; intro x hx2 hx3
      exact (mem_sdiff.mp hx2).2 (mem_inter.mp hx3).2
    exact solvable_of_csorbaPartition G τ Y X1 X2 X3 Y1 Y2
      ⟨hYvc, hYcard, hY1, hY2, hXpart, hD12, hD13, hD23,
       hSafe1, fun _ => hY1ne, hSafe2, fun _ => hY2ne, hle⟩

end PairExclusion
