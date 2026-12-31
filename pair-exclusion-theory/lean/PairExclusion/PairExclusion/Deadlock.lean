import PairExclusion.TierA

/-!
# Deadlock Criteria: Tier 1 Soundness & Repaired `m_constr ≤ 6` Evacuation (§3.3, §7.3)

1. `tier1_soundness`: Proves **for ALL `τ`, ALL `n`, and ALL graphs `G`** that if some
   `τ`-element core `C_τ` satisfies `k_shared + ν(G_private) ≥ 2 * τ + 1`, then `(G, τ)`
   is UNSOLVABLE (`¬ Solvable G τ`).
2. `pairScore`, `Tier2Fires`, `Tier3Fires`: Formal specifications of v3 Tiers 2 and 3.
3. `evacuation_two_shuttle_no_iso`, `evacuation_two_shuttle_solvable`: Repaired
   `m_constr ≤ 6` 2-shuttle evacuation theorem (§3.3, §7.3C) assuming an *independent*
   3-vertex-cover `C₃` (`Safe G C₃`, `IsVC G C₃`), proving `L_min ≤ 7` when `iso = 0`
   and `Solvable G 3` for arbitrary `iso` (`Iso` is ferried while `C₃` is parked on `R`
   and `M` stays on `L`, prior to the `M₁ / C₃ / M₂` swap).
4. `evacuation_iso_needs_more_than_7`: Shows `m_constr = 6, iso = 4` (`n = 13`) has
   `L_min ≥ 9 > 7` by Capacity Floor (refuting §3.3's unqualified `L_min ≤ 7` claim).
-/

namespace PairExclusion

open Finset

variable {V : Type*} [Fintype V] [DecidableEq V]

/-! ## 1. Tier 1 Soundness (All `τ`, All `n`) -/

/-- `IsPrivateMatching G C_τ S_priv M`: `M` is a set of vertex-disjoint edges `(c, p)`
with `c ∈ C_τ`, `p ∈ S_priv`, and `G.Adj c p`. -/
def IsPrivateMatching (G : SimpleGraph V) (C_τ S_priv : Finset V) (M : Finset (V × V)) : Prop :=
  (∀ e ∈ M, e.1 ∈ C_τ ∧ e.2 ∈ S_priv ∧ G.Adj e.1 e.2) ∧
  (∀ e1 ∈ M, ∀ e2 ∈ M, e1 ≠ e2 → e1.1 ≠ e2.1 ∧ e1.2 ≠ e2.2)

private def Tier1Inv (G : SimpleGraph V) (C_τ X : Finset V) (τ : ℕ) (s : State V) : Prop :=
  (X \ s.left).card ≤ τ ∧
  (s.escL = true → Safe G (univ \ s.left)) ∧
  (s.escL = false → Disjoint C_τ s.left)

private lemma tier1Inv_init (G : SimpleGraph V) (C_τ X : Finset V) (τ : ℕ) :
    Tier1Inv G C_τ X τ (State.init : State V) := by
  refine ⟨?_, fun _ => ?_, by simp [State.init]⟩
  · simp [State.init, Finset.sdiff_eq_empty_iff_subset.mpr (subset_univ X)]
  · simp [State.init]
    intro u hu; simp at hu

private lemma tier1Inv_step (G : SimpleGraph V) (C_τ S_shared S_priv : Finset V)
    (M : Finset (V × V))
    (h_sh_adj : ∀ c ∈ C_τ, ∀ x ∈ S_shared, G.Adj c x)
    (h_sh_disj_C : Disjoint S_shared C_τ)
    (h_pr_disj_C : Disjoint S_priv C_τ)
    (h_sh_pr_disj : Disjoint S_shared S_priv)
    (hM : IsPrivateMatching G C_τ S_priv M)
    (h_score : 2 * C_τ.card + 1 ≤ S_shared.card + M.card)
    (s : State V) (S : Finset V)
    (hinv : Tier1Inv G C_τ (S_shared ∪ M.image Prod.snd) C_τ.card s)
    (hleg : Legal G C_τ.card s S) :
    Tier1Inv G C_τ (S_shared ∪ M.image Prod.snd) C_τ.card (s.move S) := by
  set τ := C_τ.card
  set P_M := M.image Prod.snd
  set X := S_shared ∪ P_M
  rcases hinv with ⟨hXcard, hsafeR, _⟩
  rcases hleg with ⟨hsub, hcard, hsafe⟩
  have hPM_card : P_M.card = M.card := by
    rw [Finset.card_image_of_injOn]
    intro e1 he1 e2 he2 heq
    by_contra hne
    exact (hM.2 e1 he1 e2 he2 hne).2 heq
  have hPM_sub : P_M ⊆ S_priv := by
    intro p hp
    rcases Finset.mem_image.mp hp with ⟨e, he, rfl⟩
    exact (hM.1 e he).2.1
  have hX_disj_C : Disjoint X C_τ := by
    rw [Finset.disjoint_union_left]
    exact ⟨h_sh_disj_C, Finset.disjoint_of_subset_left hPM_sub h_pr_disj_C⟩
  have hsh_PM_disj : Disjoint S_shared P_M :=
    Finset.disjoint_of_subset_right hPM_sub h_sh_pr_disj
  have hX_card : 2 * τ + 1 ≤ X.card := by
    rw [Finset.card_union_of_disjoint hsh_PM_disj, hPM_card]
    exact h_score
  have hMC_card : (M.image Prod.fst).card = M.card := by
    rw [Finset.card_image_of_injOn]
    intro e1 he1 e2 he2 heq
    by_contra hne
    exact (hM.2 e1 he1 e2 he2 hne).1 heq
  have hMC_sub : M.image Prod.fst ⊆ C_τ := by
    intro c hc
    rcases Finset.mem_image.mp hc with ⟨e, he, rfl⟩
    exact (hM.1 e he).1
  have hMle : M.card ≤ τ := by
    rw [← hMC_card]
    exact Finset.card_le_card hMC_sub
  cases he : s.escL
  · -- Return crossing: escL = false → true
    have hhere : s.here = univ \ s.left := by simp [State.here, he]
    have hmove : s.move S = ⟨s.left ∪ S, true⟩ := by simp [State.move, he]
    rw [hhere] at hsafe
    rw [hmove]
    have hX' : X \ (s.left ∪ S) ⊆ X \ s.left := by
      intro x hx
      simp only [mem_sdiff, mem_union, not_or] at hx ⊢
      exact ⟨hx.1, hx.2.1⟩
    have hsafeR' : Safe G (univ \ (s.left ∪ S)) := by
      intro u hu v hv huv
      simp only [mem_sdiff, mem_univ, true_and, mem_union, not_or] at hu hv
      exact hsafe u (mem_sdiff.mpr ⟨mem_sdiff.mpr ⟨mem_univ u, hu.1⟩, hu.2⟩)
                  v (mem_sdiff.mpr ⟨mem_sdiff.mpr ⟨mem_univ v, hv.1⟩, hv.2⟩) huv
    exact ⟨(Finset.card_le_card hX').trans hXcard, fun _ => hsafeR', by simp⟩
  · -- Forward crossing: escL = true → false
    have hhere : s.here = s.left := by simp [State.here, he]
    have hmove : s.move S = ⟨s.left \ S, false⟩ := by simp [State.move, he]
    rw [hhere] at hsub hsafe
    rw [hmove]
    let M_L := M.filter (fun e => e.1 ∈ s.left)
    let M_R := M.filter (fun e => e.1 ∉ s.left)
    have hMR_le : M_R.card ≤ M.card := Finset.card_filter_le _ _
    have hM_split : M_L.card + M_R.card = M.card := by
      have hpart : M = M_L ∪ M_R := by
        ext e; simp only [M_L, M_R, mem_union, mem_filter]; tauto
      have hdisj : Disjoint M_L M_R := by
        rw [Finset.disjoint_left]; intro e h1 h2
        simp only [M_L, M_R, mem_filter] at h1 h2; exact h2.2 h1.2
      rw [← Finset.card_union_of_disjoint hdisj, ← hpart]
    have hsafeR_s : Safe G (univ \ s.left) := hsafeR he
    have hX_s_bound_if : (C_τ \ s.left).Nonempty →
        (X \ s.left).card ≤ M.card - M_R.card := by
      rintro ⟨c0, hc0⟩
      simp only [mem_sdiff] at hc0
      have hc0_R : c0 ∈ univ \ s.left := mem_sdiff.mpr ⟨mem_univ c0, hc0.2⟩
      have hsh_in_L : Disjoint S_shared (univ \ s.left) := by
        rw [Finset.disjoint_left]
        intro x hx hxR
        exact hsafeR_s c0 hc0_R x hxR (h_sh_adj c0 hc0.1 x hx)
      have hsub_PM : X \ s.left ⊆ M_L.image Prod.snd := by
        intro p hp
        simp only [X, mem_sdiff, mem_union] at hp
        rcases hp with ⟨hpS | hpP, hpnotL⟩
        · exfalso
          exact Finset.disjoint_left.mp hsh_in_L hpS (mem_sdiff.mpr ⟨mem_univ p, hpnotL⟩)
        · rcases Finset.mem_image.mp hpP with ⟨e, heM, rfl⟩
          refine Finset.mem_image.mpr ⟨e, Finset.mem_filter.mpr ⟨heM, ?_⟩, rfl⟩
          by_contra he1_notL
          have he1_R : e.1 ∈ univ \ s.left := mem_sdiff.mpr ⟨mem_univ e.1, he1_notL⟩
          have he2_R : e.2 ∈ univ \ s.left := mem_sdiff.mpr ⟨mem_univ e.2, hpnotL⟩
          exact hsafeR_s e.1 he1_R e.2 he2_R (hM.1 e heM).2.2
      calc (X \ s.left).card
          ≤ (M_L.image Prod.snd).card := Finset.card_le_card hsub_PM
        _ ≤ M_L.card := Finset.card_image_le
        _ = M.card - M_R.card := by omega
    have hX_step : X \ (s.left \ S) ⊆ (X \ s.left) ∪ (S ∩ X) := by
      intro x hx
      simp only [mem_sdiff, mem_union, mem_inter] at hx ⊢
      by_cases hxl : x ∈ s.left
      · right
        refine ⟨?_, hx.1⟩
        by_contra hxS
        exact hx.2 ⟨hxl, hxS⟩
      · exact Or.inl ⟨hx.1, hxl⟩
    have hSX_disj : Disjoint (S ∩ X) (S ∩ C_τ) := by
      rw [Finset.disjoint_left]
      intro x hx1 hx2
      rw [mem_inter] at hx1 hx2
      exact Finset.disjoint_left.mp hX_disj_C hx1.2 hx2.2
    have hSX_card : (S ∩ X).card + (S ∩ C_τ).card ≤ τ := by
      rw [← Finset.card_union_of_disjoint hSX_disj]
      exact (Finset.card_le_card (Finset.union_subset Finset.inter_subset_left Finset.inter_subset_left)).trans hcard
    have hupper1 : (X \ (s.left \ S)).card ≤ (X \ s.left).card + (S ∩ X).card :=
      (Finset.card_le_card hX_step).trans (Finset.card_union_le _ _)
    have hC_disj : Disjoint C_τ (s.left \ S) := by
      rw [Finset.disjoint_left]
      by_contra hnot
      push Not at hnot
      rcases hnot with ⟨c1, hc1, hc1_L'⟩
      have hsh_sub_R' : S_shared ⊆ X \ (s.left \ S) := by
        intro x hx
        refine mem_sdiff.mpr ⟨mem_union_left _ hx, fun hxL' => ?_⟩
        exact hsafe c1 hc1_L' x hxL' (h_sh_adj c1 hc1 x hx)
      let M_L' := M.filter (fun e => e.1 ∈ s.left \ S)
      have hPM_L'_sub_R' : M_L'.image Prod.snd ⊆ X \ (s.left \ S) := by
        intro p hp
        rcases Finset.mem_image.mp hp with ⟨e, he, rfl⟩
        rw [Finset.mem_filter] at he
        refine mem_sdiff.mpr ⟨mem_union_right _ (Finset.mem_image_of_mem _ he.1), fun hpL' => ?_⟩
        exact hsafe e.1 he.2 e.2 hpL' (hM.1 e he.1).2.2
      have hdisj_sh_L' : Disjoint S_shared (M_L'.image Prod.snd) := by
        refine Finset.disjoint_of_subset_right ?_ hsh_PM_disj
        intro p hp
        rcases Finset.mem_image.mp hp with ⟨e, he, rfl⟩
        exact Finset.mem_image_of_mem _ (Finset.mem_filter.mp he).1
      have hML'_card : (M_L'.image Prod.snd).card = M_L'.card := by
        rw [Finset.card_image_of_injOn]
        intro e1 he1 e2 he2 heq
        by_contra hne
        exact (hM.2 e1 (Finset.mem_filter.mp he1).1 e2 (Finset.mem_filter.mp he2).1 hne).2 heq
      have hM_cover : M.card ≤ M_L'.card + M_R.card + (S ∩ C_τ).card := by
        let M_S := M.filter (fun e => e.1 ∈ S)
        have hsubM : M ⊆ M_L' ∪ M_R ∪ M_S := by
          intro e heM
          by_cases h1 : e.1 ∈ s.left
          · by_cases h2 : e.1 ∈ S
            · exact mem_union_right _ (Finset.mem_filter.mpr ⟨heM, h2⟩)
            · exact mem_union_left _ (mem_union_left _ (Finset.mem_filter.mpr ⟨heM, mem_sdiff.mpr ⟨h1, h2⟩⟩))
          · exact mem_union_left _ (mem_union_right _ (Finset.mem_filter.mpr ⟨heM, h1⟩))
        have hMS_card : M_S.card ≤ (S ∩ C_τ).card := by
          have hinj : (M_S.image Prod.fst).card = M_S.card := by
            rw [Finset.card_image_of_injOn]
            intro e1 he1 e2 he2 heq
            by_contra hne
            exact (hM.2 e1 (Finset.mem_filter.mp he1).1 e2 (Finset.mem_filter.mp he2).1 hne).1 heq
          rw [← hinj]
          refine Finset.card_le_card ?_
          intro c hc
          rcases Finset.mem_image.mp hc with ⟨e, he, rfl⟩
          rw [Finset.mem_filter] at he
          exact mem_inter.mpr ⟨he.2, (hM.1 e he.1).1⟩
        calc M.card ≤ (M_L' ∪ M_R ∪ M_S).card := Finset.card_le_card hsubM
          _ ≤ (M_L' ∪ M_R).card + M_S.card := Finset.card_union_le _ _
          _ ≤ M_L'.card + M_R.card + (S ∩ C_τ).card := by
              have := Finset.card_union_le M_L' M_R
              omega
      have hlower : 2 * τ + 1 ≤ (X \ (s.left \ S)).card + M_R.card + (S ∩ C_τ).card := by
        have hu : S_shared ∪ M_L'.image Prod.snd ⊆ X \ (s.left \ S) :=
          Finset.union_subset hsh_sub_R' hPM_L'_sub_R'
        have hcard_u := Finset.card_le_card hu
        rw [Finset.card_union_of_disjoint hdisj_sh_L', hML'_card] at hcard_u
        omega
      by_cases hCne : (C_τ \ s.left).Nonempty
      · have hxb := hX_s_bound_if hCne
        omega
      · rw [Finset.not_nonempty_iff_eq_empty] at hCne
        have hMR0 : M_R.card = 0 := by
          rw [Finset.card_eq_zero, Finset.filter_eq_empty_iff]
          intro e he
          simp only [not_not]
          by_contra hnot
          have : e.1 ∈ C_τ \ s.left := mem_sdiff.mpr ⟨(hM.1 e he).1, hnot⟩
          rw [hCne] at this
          simp at this
        omega
    refine ⟨?_, by simp, fun _ => hC_disj⟩
    have hC_sub_S : C_τ ∩ s.left ⊆ S ∩ C_τ := by
      intro c hc
      rw [mem_inter] at hc ⊢
      refine ⟨?_, hc.1⟩
      by_contra hcS
      exact Finset.disjoint_left.mp hC_disj hc.1 (mem_sdiff.mpr ⟨hc.2, hcS⟩)
    have hC_sub_card := Finset.card_le_card hC_sub_S
    change (X \ (s.left \ S)).card ≤ τ
    by_cases hCne : (C_τ \ s.left).Nonempty
    · have hxb := hX_s_bound_if hCne
      have ha_eq : (C_τ \ s.left).card + (C_τ ∩ s.left).card = τ :=
        Finset.card_sdiff_add_card_inter C_τ s.left
      have hunmatched : (C_τ \ s.left) \ (M_R.image Prod.fst) ⊆ C_τ \ (M.image Prod.fst) := by
        intro c hc
        simp only [mem_sdiff] at hc ⊢
        refine ⟨hc.1.1, fun hcm => hc.2 ?_⟩
        rcases Finset.mem_image.mp hcm with ⟨e, heM, rfl⟩
        exact Finset.mem_image_of_mem _ (Finset.mem_filter.mpr ⟨heM, hc.1.2⟩)
      have hMR_fst_card : (M_R.image Prod.fst).card = M_R.card := by
        rw [Finset.card_image_of_injOn]
        intro e1 he1 e2 he2 heq
        by_contra hne
        exact (hM.2 e1 (Finset.mem_filter.mp he1).1 e2 (Finset.mem_filter.mp he2).1 hne).1 heq
      have hsub_cov : C_τ \ s.left ⊆ ((C_τ \ s.left) \ M_R.image Prod.fst) ∪ M_R.image Prod.fst := by
        intro c hc
        by_cases hcm : c ∈ M_R.image Prod.fst
        · exact mem_union_right _ hcm
        · exact mem_union_left _ (mem_sdiff.mpr ⟨hc, hcm⟩)
      have hdiff1 : (C_τ \ s.left).card ≤ ((C_τ \ s.left) \ (M_R.image Prod.fst)).card + M_R.card := by
        rw [← hMR_fst_card]
        exact (Finset.card_le_card hsub_cov).trans (Finset.card_union_le _ _)
      have hdiff2 : (C_τ \ (M.image Prod.fst)).card = τ - M.card := by
        rw [Finset.card_sdiff_of_subset hMC_sub, hMC_card]
      have hcard_u := Finset.card_le_card hunmatched
      omega
    · rw [Finset.not_nonempty_iff_eq_empty] at hCne
      have hC_in_L : C_τ ∩ s.left = C_τ := by
        ext c; simp only [mem_inter, and_iff_left_iff_imp]
        intro hc
        by_contra hnot
        have : c ∈ C_τ \ s.left := mem_sdiff.mpr ⟨hc, hnot⟩
        rw [hCne] at this; simp at this
      rw [hC_in_L] at hC_sub_card
      omega

private lemma tier1Inv_solves (G : SimpleGraph V) (C_τ S_shared S_priv : Finset V)
    (M : Finset (V × V))
    (h_sh_adj : ∀ c ∈ C_τ, ∀ x ∈ S_shared, G.Adj c x)
    (h_sh_disj_C : Disjoint S_shared C_τ)
    (h_pr_disj_C : Disjoint S_priv C_τ)
    (h_sh_pr_disj : Disjoint S_shared S_priv)
    (hM : IsPrivateMatching G C_τ S_priv M)
    (h_score : 2 * C_τ.card + 1 ≤ S_shared.card + M.card) :
    ∀ (s : State V) (p : List (Finset V)),
      Tier1Inv G C_τ (S_shared ∪ M.image Prod.snd) C_τ.card s →
      Solves G C_τ.card s p → False
  | s, [], hinv, hs => by
      simp only [Solves] at hs
      have hX_bound := hinv.1
      rw [hs.1, Finset.sdiff_empty] at hX_bound
      have hPM_card : (M.image Prod.snd).card = M.card := by
        rw [Finset.card_image_of_injOn]
        intro e1 he1 e2 he2 heq
        by_contra hne
        exact (hM.2 e1 he1 e2 he2 hne).2 heq
      have hPM_sub : M.image Prod.snd ⊆ S_priv := by
        intro p hp; rcases Finset.mem_image.mp hp with ⟨e, he, rfl⟩; exact (hM.1 e he).2.1
      have hdisj : Disjoint S_shared (M.image Prod.snd) :=
        Finset.disjoint_of_subset_right hPM_sub h_sh_pr_disj
      rw [Finset.card_union_of_disjoint hdisj, hPM_card] at hX_bound
      omega
  | s, S :: p, hinv, hs => by
      simp only [Solves] at hs
      exact tier1Inv_solves G C_τ S_shared S_priv M h_sh_adj h_sh_disj_C h_pr_disj_C
        h_sh_pr_disj hM h_score (s.move S) p
        (tier1Inv_step G C_τ S_shared S_priv M h_sh_adj h_sh_disj_C h_pr_disj_C
          h_sh_pr_disj hM h_score s S hinv hs.1) hs.2

/-- **Tier 1 Soundness (§3.3, §7.3B)** — proved unconditionally for ALL `τ`, ALL `n`,
and ALL graphs `G`: if `k_shared + ν(G_private) ≥ 2τ + 1` for some `τ`-element core `C_τ`,
then `(G, τ)` is unsolvable. -/
theorem tier1_soundness (G : SimpleGraph V) (C_τ S_shared S_priv : Finset V)
    (M : Finset (V × V))
    (h_sh_adj : ∀ c ∈ C_τ, ∀ x ∈ S_shared, G.Adj c x)
    (h_sh_disj_C : Disjoint S_shared C_τ)
    (h_pr_disj_C : Disjoint S_priv C_τ)
    (h_sh_pr_disj : Disjoint S_shared S_priv)
    (hM : IsPrivateMatching G C_τ S_priv M)
    (h_score : 2 * C_τ.card + 1 ≤ S_shared.card + M.card) :
    ¬ Solvable G C_τ.card := by
  rintro ⟨p, hp⟩
  exact tier1Inv_solves G C_τ S_shared S_priv M h_sh_adj h_sh_disj_C h_pr_disj_C
    h_sh_pr_disj hM h_score State.init p (tier1Inv_init G C_τ _ C_τ.card) hp

omit [Fintype V] in
/-- Under the Tier 1 matching and score hypotheses, `S_shared` must be nonempty
(since `M.card ≤ C_τ.card` and `S_shared.card + M.card ≥ 2 * C_τ.card + 1`). -/
theorem tier1_shared_nonempty (G : SimpleGraph V) (C_τ S_shared S_priv : Finset V)
    (M : Finset (V × V))
    (hM : IsPrivateMatching G C_τ S_priv M)
    (h_score : 2 * C_τ.card + 1 ≤ S_shared.card + M.card) :
    S_shared.Nonempty := by
  have hMC_card : (M.image Prod.fst).card = M.card := by
    rw [Finset.card_image_of_injOn]
    intro e1 he1 e2 he2 heq
    by_contra hne
    exact (hM.2 e1 he1 e2 he2 hne).1 heq
  have hMC_sub : M.image Prod.fst ⊆ C_τ := by
    intro c hc
    rcases Finset.mem_image.mp hc with ⟨e, he, rfl⟩
    exact (hM.1 e he).1
  have hMle : M.card ≤ C_τ.card := by
    rw [← hMC_card]
    exact Finset.card_le_card hMC_sub
  exact Finset.card_pos.mp (by omega)

/-- **Tier 1 Core One-Sidedness**: on any bipartite graph with bipartition `(A, univ \ A)`,
any core `C_τ` satisfying the Tier 1 hypotheses lies entirely on one side of the bipartition. -/
theorem tier1_core_one_sided (G : SimpleGraph V) (C_τ S_shared S_priv A : Finset V)
    (M : Finset (V × V))
    (hA : Safe G A) (hB : Safe G (univ \ A))
    (h_sh_adj : ∀ c ∈ C_τ, ∀ x ∈ S_shared, G.Adj c x)
    (hM : IsPrivateMatching G C_τ S_priv M)
    (h_score : 2 * C_τ.card + 1 ≤ S_shared.card + M.card) :
    C_τ ⊆ A ∨ C_τ ⊆ univ \ A := by
  obtain ⟨s, hs⟩ := tier1_shared_nonempty G C_τ S_shared S_priv M hM h_score
  by_cases hsA : s ∈ A
  · right
    intro c hc
    refine mem_sdiff.mpr ⟨mem_univ c, fun hcA => ?_⟩
    exact hA c hcA s hsA (h_sh_adj c hc s hs)
  · left
    intro c hc
    by_contra hcA
    have hsB : s ∈ univ \ A := mem_sdiff.mpr ⟨mem_univ s, hsA⟩
    have hcB : c ∈ univ \ A := mem_sdiff.mpr ⟨mem_univ c, hcA⟩
    exact hB c hcB s hsB (h_sh_adj c hc s hs)

/-! ## 2. Tiers 2 & 3 Specifications (§7.3C) -/

/-- Closed-form pair score `(k₃ + s_ij) + 1_{s_ik+p_i ≥ 1} + 1_{s_jk+p_j ≥ 1}` (§7.3C). -/
def pairScore (G : SimpleGraph V) [DecidableRel G.Adj] (h1 h2 : V) : ℕ :=
  let n1 := univ.filter (fun v => G.Adj h1 v)
  let n2 := univ.filter (fun v => G.Adj h2 v)
  (n1 ∩ n2).card + (if (n1 \ n2).Nonempty then 1 else 0) + (if (n2 \ n1).Nonempty then 1 else 0)

def Tier2Fires (G : SimpleGraph V) [DecidableRel G.Adj] (h1 h2 h3 : V) : Prop :=
  let C3 : Finset V := {h1, h2, h3}
  let mConstr := ((univ \ C3).filter (fun v => G.Adj h1 v ∨ G.Adj h2 v ∨ G.Adj h3 v)).card
  6 ≤ min (pairScore G h1 h2) (min (pairScore G h2 h3) (pairScore G h1 h3)) ∧ 7 ≤ mConstr

def Tier3Fires (G : SimpleGraph V) [DecidableRel G.Adj] (h1 h2 h3 : V) : Prop :=
  let sat := univ \ ({h1, h2, h3} : Finset V)
  let s12 := (sat.filter (fun v => G.Adj h1 v ∧ G.Adj h2 v ∧ ¬ G.Adj h3 v)).card
  let s23 := (sat.filter (fun v => ¬ G.Adj h1 v ∧ G.Adj h2 v ∧ G.Adj h3 v)).card
  let s13 := (sat.filter (fun v => G.Adj h1 v ∧ ¬ G.Adj h2 v ∧ G.Adj h3 v)).card
  let deg1 := (univ.filter (fun v => G.Adj h1 v)).card
  let deg2 := (univ.filter (fun v => G.Adj h2 v)).card
  let deg3 := (univ.filter (fun v => G.Adj h3 v)).card
  let sZeros := (if s12 = 0 then 1 else 0) + (if s23 = 0 then 1 else 0) + (if s13 = 0 then 1 else 0)
  min (pairScore G h1 h2) (min (pairScore G h2 h3) (pairScore G h1 h3)) = 5 ∧
  5 ≤ min deg1 (min deg2 deg3) ∧
  sZeros ≤ 1

/-! ## 3. Repaired `m_constr ≤ 2τ` 2-Shuttle Evacuation (§3.3, §7.3C) & Csorba Dichotomy -/

private lemma split_le_two_tau (τ : ℕ) (M : Finset V) (hM : M.card ≤ 2 * τ) :
    ∃ M₁ ⊆ M, M₁.card ≤ τ ∧ (M \ M₁).card ≤ τ := by
  by_cases hτ : M.card ≤ τ
  · exact ⟨M, subset_refl _, hτ, by simp⟩
  · have hge : τ ≤ M.card := by omega
    obtain ⟨M₁, hsub, hcard⟩ := Finset.exists_subset_card_eq hge
    refine ⟨M₁, hsub, by omega, ?_⟩
    rw [Finset.card_sdiff_of_subset hsub]
    omega

/-- From `⟨M, true⟩` (`C_τ` and `Iso` on `R`, `M` on `L` with `|M| ≤ 2 * τ`),
`[M₁, C_τ, M \ M₁, ∅, C_τ]` solves the puzzle in 5 crossings. -/
private lemma two_shuttle_tail_gen (G : SimpleGraph V) (τ : ℕ) (C_τ M : Finset V)
    (hC_card : C_τ.card ≤ τ) (hC_safe : Safe G C_τ) (hSat_safe : Safe G (univ \ C_τ))
    (hM_sub : M ⊆ univ \ C_τ) (hM_card : M.card ≤ 2 * τ) :
    ∃ p, Solves G τ ⟨M, true⟩ p ∧ p.length = 5 := by
  obtain ⟨M₁, hM1_sub, hM1_card, hM2_card⟩ := split_le_two_tau τ M hM_card
  have hdisjMC : Disjoint M C_τ := Finset.disjoint_of_subset_left hM_sub Finset.sdiff_disjoint
  have hC_subR : C_τ ⊆ univ \ (M \ M₁) := by
    intro c hc
    refine mem_sdiff.mpr ⟨mem_univ c, fun hmem => ?_⟩
    exact Finset.disjoint_left.mp hdisjMC (Finset.sdiff_subset hmem) hc
  refine ⟨[M₁, C_τ, M \ M₁, ∅, C_τ], ?_, by simp⟩
  simp only [Solves, Legal, State.here, State.move, Bool.false_eq_true, ↓reduceIte]
  refine ⟨⟨hM1_sub, hM1_card, fun u hu v hv huv =>
    hSat_safe u (hM_sub (Finset.sdiff_subset hu)) v (hM_sub (Finset.sdiff_subset hv)) huv⟩, ?_⟩
  refine ⟨⟨hC_subR, hC_card, ?_⟩, ?_⟩
  · intro u hu v hv huv
    rw [mem_sdiff, mem_sdiff] at hu hv
    exact hSat_safe u (mem_sdiff.mpr ⟨mem_univ u, hu.2⟩) v (mem_sdiff.mpr ⟨mem_univ v, hv.2⟩) huv
  · have hdisj_M2_C : Disjoint (M \ M₁) C_τ :=
      Finset.disjoint_of_subset_left Finset.sdiff_subset hdisjMC
    have hleft3 : ((M \ M₁) ∪ C_τ) \ (M \ M₁) = C_τ :=
      Finset.union_sdiff_cancel_left hdisj_M2_C
    refine ⟨⟨Finset.subset_union_left, hM2_card, ?_⟩, ?_⟩
    · rw [hleft3]; exact hC_safe
    · rw [hleft3]
      refine ⟨⟨Finset.empty_subset _, Nat.zero_le _, ?_⟩, ?_⟩
      · simpa using hSat_safe
      · simp only [union_empty, sdiff_self]
        exact ⟨⟨subset_refl _, hC_card, fun u hu => by simp at hu⟩, rfl, trivial⟩

/-- Given `C_τ` already on `R` (`⟨M ∪ Iso, false⟩`), we ferry `Iso` in chunks of `≤ τ`
while `C_τ` stays on `R`, ending at `⟨M, true⟩` for `two_shuttle_tail_gen`. -/
private lemma ferry_iso_with_core_right_gen (G : SimpleGraph V) (τ : ℕ) (hτ : 1 ≤ τ)
    (C_τ M : Finset V)
    (hC_safe : Safe G C_τ) (hSat_safe : Safe G (univ \ C_τ))
    (hM_sub : M ⊆ univ \ C_τ)
    (hiso : ∀ u, u ∈ (univ \ C_τ) \ M → ∀ v, ¬ G.Adj u v) :
    ∀ (k : ℕ) (Iso : Finset V), Iso.card ≤ k →
      Iso ⊆ (univ \ C_τ) \ M →
      ∀ (p_end : List (Finset V)),
        Solves G τ ⟨M, true⟩ p_end →
        ∃ p, Solves G τ ⟨M ∪ Iso, false⟩ p ∧ p.length ≤ 2 * k + 1 + p_end.length
  | 0, Iso, hcard, _, p_end, hpend => by
      have h0 : Iso = ∅ := Finset.card_eq_zero.mp (by omega)
      subst h0
      refine ⟨∅ :: p_end, ?_, by simp⟩
      simp only [Solves, Legal, State.here, State.move, Bool.false_eq_true, ↓reduceIte,
        union_empty, sdiff_empty]
      refine ⟨⟨Finset.empty_subset _, Nat.zero_le _, ?_⟩, hpend⟩
      intro u hu v hv huv
      rw [mem_sdiff] at hu hv
      by_cases huC : u ∈ C_τ
      · by_cases hvC : v ∈ C_τ
        · exact hC_safe u huC v hvC huv
        · exact hiso v (mem_sdiff.mpr ⟨mem_sdiff.mpr ⟨mem_univ v, hvC⟩, hv.2⟩) u huv.symm
      · exact hiso u (mem_sdiff.mpr ⟨mem_sdiff.mpr ⟨mem_univ u, huC⟩, hu.2⟩) v huv
  | k + 1, Iso, hcard, hIso_sub, p_end, hpend => by
      by_cases h0 : Iso = ∅
      · subst h0
        refine ⟨∅ :: p_end, ?_, by simp⟩
        simp only [Solves, Legal, State.here, State.move, Bool.false_eq_true, ↓reduceIte,
          union_empty, sdiff_empty]
        refine ⟨⟨Finset.empty_subset _, Nat.zero_le _, ?_⟩, hpend⟩
        intro u hu v hv huv
        rw [mem_sdiff] at hu hv
        by_cases huC : u ∈ C_τ
        · by_cases hvC : v ∈ C_τ
          · exact hC_safe u huC v hvC huv
          · exact hiso v (mem_sdiff.mpr ⟨mem_sdiff.mpr ⟨mem_univ v, hvC⟩, hv.2⟩) u huv.symm
        · exact hiso u (mem_sdiff.mpr ⟨mem_sdiff.mpr ⟨mem_univ u, huC⟩, hu.2⟩) v huv
      · by_cases hleτ : Iso.card ≤ τ
        · have hdisj : Disjoint M Iso := by
            rw [Finset.disjoint_left]
            intro x hxM hxI
            exact (mem_sdiff.mp (hIso_sub hxI)).2 hxM
          have hleft : (M ∪ Iso) \ Iso = M := Finset.union_sdiff_cancel_right hdisj
          have hsafeR_init : Safe G (univ \ (M ∪ Iso)) := by
            intro u hu v hv huv
            rw [mem_sdiff] at hu hv
            have hu_notM : u ∉ M := fun h => hu.2 (mem_union_left _ h)
            have hv_notM : v ∉ M := fun h => hv.2 (mem_union_left _ h)
            by_cases huC : u ∈ C_τ
            · by_cases hvC : v ∈ C_τ
              · exact hC_safe u huC v hvC huv
              · exact hiso v (mem_sdiff.mpr ⟨mem_sdiff.mpr ⟨mem_univ v, hvC⟩, hv_notM⟩) u huv.symm
            · exact hiso u (mem_sdiff.mpr ⟨mem_sdiff.mpr ⟨mem_univ u, huC⟩, hu_notM⟩) v huv
          refine ⟨∅ :: Iso :: ∅ :: p_end, ?_, by simp; omega⟩
          simp only [Solves, Legal, State.here, State.move, Bool.false_eq_true, ↓reduceIte,
            union_empty, sdiff_empty]
          refine ⟨⟨Finset.empty_subset _, Nat.zero_le _, hsafeR_init⟩, ?_⟩
          refine ⟨⟨Finset.subset_union_right, hleτ, ?_⟩, ?_⟩
          · rw [hleft]
            exact fun u hu v hv huv => hSat_safe u (hM_sub hu) v (hM_sub hv) huv
          · rw [hleft]
            refine ⟨⟨Finset.empty_subset _, Nat.zero_le _, ?_⟩, hpend⟩
            intro u hu v hv huv
            rw [mem_sdiff] at hu hv
            by_cases huC : u ∈ C_τ
            · by_cases hvC : v ∈ C_τ
              · exact hC_safe u huC v hvC huv
              · exact hiso v (mem_sdiff.mpr ⟨mem_sdiff.mpr ⟨mem_univ v, hvC⟩, hv.2⟩) u huv.symm
            · exact hiso u (mem_sdiff.mpr ⟨mem_sdiff.mpr ⟨mem_univ u, huC⟩, hu.2⟩) v huv
        · obtain ⟨S, hSsub, hScard⟩ := Finset.exists_subset_card_eq (show τ ≤ Iso.card by omega)
          have hrem_card : (Iso \ S).card ≤ k := by
            rw [Finset.card_sdiff_of_subset hSsub]
            omega
          have hrem_sub : Iso \ S ⊆ (univ \ C_τ) \ M :=
            Finset.Subset.trans Finset.sdiff_subset hIso_sub
          obtain ⟨p', hp', hlen'⟩ :=
            ferry_iso_with_core_right_gen G τ hτ C_τ M hC_safe hSat_safe hM_sub hiso k (Iso \ S) hrem_card hrem_sub p_end hpend
          have hdisjM : Disjoint M Iso := by
            rw [Finset.disjoint_left]
            intro x hxM hxI
            exact (mem_sdiff.mp (hIso_sub hxI)).2 hxM
          have hdisjMS : Disjoint M S := Finset.disjoint_of_subset_right hSsub hdisjM
          have hleft_eq : (M ∪ Iso) \ S = M ∪ (Iso \ S) := by
            ext x
            simp only [mem_sdiff, mem_union]
            constructor
            · rintro ⟨hxM | hxI, hxS⟩
              · exact Or.inl hxM
              · exact Or.inr ⟨hxI, hxS⟩
            · rintro (hxM | ⟨hxI, hxS⟩)
              · exact ⟨Or.inl hxM, fun hxS => Finset.disjoint_left.mp hdisjMS hxM hxS⟩
              · exact ⟨Or.inr hxI, hxS⟩
          have hsafeR_init : Safe G (univ \ (M ∪ Iso)) := by
            intro u hu v hv huv
            rw [mem_sdiff] at hu hv
            have hu_notM : u ∉ M := fun h => hu.2 (mem_union_left _ h)
            have hv_notM : v ∉ M := fun h => hv.2 (mem_union_left _ h)
            by_cases huC : u ∈ C_τ
            · by_cases hvC : v ∈ C_τ
              · exact hC_safe u huC v hvC huv
              · exact hiso v (mem_sdiff.mpr ⟨mem_sdiff.mpr ⟨mem_univ v, hvC⟩, hv_notM⟩) u huv.symm
            · exact hiso u (mem_sdiff.mpr ⟨mem_sdiff.mpr ⟨mem_univ u, huC⟩, hu_notM⟩) v huv
          have hsafeL : Safe G ((M ∪ Iso) \ S) := by
            rw [hleft_eq]
            intro u hu v hv huv
            have hu' : u ∈ univ \ C_τ := by
              rcases mem_union.mp hu with h | h
              · exact hM_sub h
              · exact (mem_sdiff.mp (hrem_sub h)).1
            have hv' : v ∈ univ \ C_τ := by
              rcases mem_union.mp hv with h | h
              · exact hM_sub h
              · exact (mem_sdiff.mp (hrem_sub h)).1
            exact hSat_safe u hu' v hv' huv
          refine ⟨∅ :: S :: p', ?_, by simp; omega⟩
          simp only [Solves, Legal, State.here, State.move, Bool.false_eq_true, ↓reduceIte,
            union_empty, sdiff_empty]
          refine ⟨⟨Finset.empty_subset _, Nat.zero_le _, hsafeR_init⟩, ?_⟩
          refine ⟨⟨Finset.Subset.trans hSsub Finset.subset_union_right, by omega, hsafeL⟩, ?_⟩
          rw [hleft_eq]
          exact hp'

/-- **General 2-shuttle evacuation (`iso = 0`, arbitrary `τ ≥ 1`)**: when `C_τ` is an
independent vertex cover of size `≤ τ` and all satellites satisfy `|V \ C_τ| ≤ 2 * τ`,
there is a valid plan of length `≤ 7`. -/
theorem evacuation_two_shuttle_no_iso_gen (G : SimpleGraph V) (τ : ℕ) (C_τ : Finset V)
    (_hτ : 1 ≤ τ) (hC_card : C_τ.card ≤ τ) (hC_safe : Safe G C_τ) (hvc : IsVC G C_τ)
    (h_le : (univ \ C_τ).card ≤ 2 * τ) :
    ∃ p, Plan G τ p ∧ p.length ≤ 7 := by
  have hSat_safe : Safe G (univ \ C_τ) := edgeless_satellites G C_τ hvc
  obtain ⟨p_tail, hp_tail, hlen_tail⟩ :=
    two_shuttle_tail_gen G τ C_τ (univ \ C_τ) hC_card hC_safe hSat_safe (subset_refl _) h_le
  refine ⟨C_τ :: ∅ :: p_tail, ?_, by simp [hlen_tail]⟩
  simp only [Plan, Solves, State.init, Legal, State.here, State.move,
    Bool.false_eq_true, ↓reduceIte]
  refine ⟨⟨subset_univ _, hC_card, hSat_safe⟩, ?_⟩
  refine ⟨⟨Finset.empty_subset _, Nat.zero_le _, ?_⟩, ?_⟩
  · have hC_eq : univ \ (univ \ C_τ) = C_τ := by ext x; simp
    simpa [hC_eq] using hC_safe
  · simp only [union_empty]
    exact hp_tail

/-- **General 2-shuttle evacuation (arbitrary `τ ≥ 1`, arbitrary `iso`)**: when `C_τ` is
an independent vertex cover of size `≤ τ` and `m_constr ≤ 2 * τ`, `(G, τ)` is always
`Solvable G τ`. -/
theorem evacuation_two_shuttle_solvable_gen (G : SimpleGraph V) [DecidableRel G.Adj]
    (τ : ℕ) (C_τ : Finset V)
    (hτ : 1 ≤ τ) (hC_card : C_τ.card ≤ τ) (hC_safe : Safe G C_τ) (hvc : IsVC G C_τ)
    (h_le : ((univ \ C_τ).filter (fun v => ∃ h ∈ C_τ, G.Adj h v)).card ≤ 2 * τ) :
    Solvable G τ := by
  let M := (univ \ C_τ).filter (fun v => ∃ h ∈ C_τ, G.Adj h v)
  let Iso := (univ \ C_τ) \ M
  have hSat_safe : Safe G (univ \ C_τ) := edgeless_satellites G C_τ hvc
  have hM_sub : M ⊆ univ \ C_τ := Finset.filter_subset (fun v => ∃ h ∈ C_τ, G.Adj h v) (univ \ C_τ)
  have hiso : ∀ u, u ∈ (univ \ C_τ) \ M → ∀ v, ¬ G.Adj u v := by
    intro u hu v huv
    rw [mem_sdiff] at hu
    by_cases hvC : v ∈ C_τ
    · exact hu.2 (Finset.mem_filter.mpr ⟨hu.1, ⟨v, hvC, huv.symm⟩⟩)
    · exact hSat_safe u hu.1 v (mem_sdiff.mpr ⟨mem_univ v, hvC⟩) huv
  obtain ⟨p_tail, hp_tail, _⟩ :=
    two_shuttle_tail_gen G τ C_τ M hC_card hC_safe hSat_safe hM_sub h_le
  obtain ⟨p_iso, hp_iso, _⟩ :=
    ferry_iso_with_core_right_gen G τ hτ C_τ M hC_safe hSat_safe hM_sub hiso Iso.card Iso le_rfl (subset_refl _) p_tail hp_tail
  have h_eq : univ \ C_τ = M ∪ Iso := by
    ext x
    by_cases hxM : x ∈ M
    · have := hM_sub hxM
      simp [Iso, hxM, this]
    · simp [Iso, hxM]
  refine ⟨C_τ :: p_iso, ?_⟩
  simp only [Plan, Solves, State.init, Legal, State.here, State.move, ite_true]
  refine ⟨⟨subset_univ _, hC_card, hSat_safe⟩, ?_⟩
  rw [← h_eq] at hp_iso
  exact hp_iso

/-- **Repaired 2-shuttle evacuation (`iso = 0`)**: when `C₃` is an independent 3-vertex-cover
and all satellites are constrained (`m_constr ≤ 6`, `iso = 0`), there is a valid plan of
length `≤ 7`. -/
theorem evacuation_two_shuttle_no_iso (G : SimpleGraph V) (C₃ : Finset V)
    (hC_card : C₃.card ≤ 3) (hC_safe : Safe G C₃) (hvc : IsVC G C₃)
    (h_le6 : (univ \ C₃).card ≤ 6) :
    ∃ p, Plan G 3 p ∧ p.length ≤ 7 :=
  evacuation_two_shuttle_no_iso_gen G 3 C₃ (by omega) hC_card hC_safe hvc (by simpa using h_le6)

/-- **Repaired 2-shuttle evacuation (arbitrary `iso`)**: when `C₃` is an independent
3-vertex-cover and `m_constr ≤ 6`, `(G, 3)` is always `Solvable G 3` (regardless of `iso`). -/
theorem evacuation_two_shuttle_solvable (G : SimpleGraph V) [DecidableRel G.Adj] (C₃ : Finset V)
    (hC_card : C₃.card ≤ 3) (hC_safe : Safe G C₃) (hvc : IsVC G C₃)
    (h_le6 : ((univ \ C₃).filter (fun v => ∃ h ∈ C₃, G.Adj h v)).card ≤ 6) :
    Solvable G 3 :=
  evacuation_two_shuttle_solvable_gen G 3 C₃ (by omega) hC_card hC_safe hvc (by simpa using h_le6)

/-- **Csorba's Complete Bipartite Dichotomy**: for `G ≃ K_{τ, |V \ C_τ|}` with `1 ≤ τ` and
`|C_τ| = τ`, `(G, τ)` is solvable if and only if `|V \ C_τ| ≤ 2 * τ`. -/
theorem csorba_complete_bipartite (G : SimpleGraph V) (τ : ℕ) (C_τ : Finset V)
    (hτ : 1 ≤ τ) (hC_card : C_τ.card = τ)
    (hC_safe : Safe G C_τ) (hSat_safe : Safe G (univ \ C_τ))
    (h_complete : ∀ c ∈ C_τ, ∀ v ∈ univ \ C_τ, G.Adj c v) :
    Solvable G τ ↔ (univ \ C_τ).card ≤ 2 * τ := by
  constructor
  · intro hsol
    by_contra hgt
    have h_score : 2 * C_τ.card + 1 ≤ (univ \ C_τ).card + (∅ : Finset (V × V)).card := by
      simp only [Finset.card_empty, add_zero]
      omega
    have hM : IsPrivateMatching G C_τ ∅ ∅ := ⟨by simp, by simp⟩
    have h_unsolv := tier1_soundness G C_τ (univ \ C_τ) ∅ ∅
      h_complete Finset.sdiff_disjoint (Finset.disjoint_empty_left _)
      (Finset.disjoint_empty_right _) hM h_score
    rw [hC_card] at h_unsolv
    exact h_unsolv hsol
  · intro h_le
    have hvc : IsVC G C_τ := by
      intro u v huv
      by_contra hnot
      push Not at hnot
      exact hSat_safe u (mem_sdiff.mpr ⟨mem_univ u, hnot.1⟩)
        v (mem_sdiff.mpr ⟨mem_univ v, hnot.2⟩) huv
    obtain ⟨p, hp, _⟩ :=
      evacuation_two_shuttle_no_iso_gen G τ C_τ hτ (le_of_eq hC_card) hC_safe hvc h_le
    exact ⟨p, hp⟩

/-- Refutation of §3.3's claim that `m_constr ≤ 6` achieves `L_min ≤ 7` regardless of
edge wiring: with `m_constr = 6, iso = 4` (`n = 13`), Capacity Floor gives `L_min ≥ 9`. -/
theorem evacuation_iso_needs_more_than_7 (G : SimpleGraph (Fin 13))
    (p : List (Finset (Fin 13))) (hp : Plan G 3 p) :
    9 ≤ p.length := by
  have h := plan_capacity_floor G 3 p hp (by omega)
  simp at h
  omega

/-- Concrete 13-vertex witness `K_{3,6} ⊔ 4K₁`:
core `C₃ = {0, 1, 2}`, constrained satellites `{3, ..., 8}`, isolated `{9, ..., 12}`. -/
def k36Iso4Graph : SimpleGraph (Fin 13) where
  Adj u v := (u.val < 3 ∧ 3 ≤ v.val ∧ v.val < 9) ∨ (v.val < 3 ∧ 3 ≤ u.val ∧ u.val < 9)
  symm := ⟨fun _ _ h => h.symm⟩
  loopless := ⟨fun u h => by rcases h with ⟨h1, h2, _⟩ | ⟨h1, h2, _⟩ <;> omega⟩

instance : DecidableRel k36Iso4Graph.Adj := fun u v =>
  inferInstanceAs (Decidable ((u.val < 3 ∧ 3 ≤ v.val ∧ v.val < 9) ∨
    (v.val < 3 ∧ 3 ≤ u.val ∧ u.val < 9)))

/-- Concrete `Fin 13` witness showing `k36Iso4Graph` (`K_{3,6} ⊔ 4K₁`, `m_constr = 6, iso = 4`)
is solvable at capacity `τ = 3` yet every valid plan has length `≥ 9`. -/
theorem evacuation_iso_needs_more_than_7_witness :
    Solvable k36Iso4Graph 3 ∧ ∀ p, Plan k36Iso4Graph 3 p → 9 ≤ p.length := by
  refine ⟨?_, evacuation_iso_needs_more_than_7 k36Iso4Graph⟩
  let C₃ : Finset (Fin 13) := {0, 1, 2}
  have hC_card : C₃.card ≤ 3 := Finset.card_le_three
  have hC_safe : Safe k36Iso4Graph C₃ := by
    intro u hu v hv huv
    have hu_lt : u.val < 3 := by
      simp only [C₃, mem_insert, mem_singleton] at hu
      rcases hu with rfl | rfl | rfl <;> decide
    have hv_lt : v.val < 3 := by
      simp only [C₃, mem_insert, mem_singleton] at hv
      rcases hv with rfl | rfl | rfl <;> decide
    rcases huv with ⟨_, h2, _⟩ | ⟨_, h2, _⟩ <;> omega
  have hvc : IsVC k36Iso4Graph C₃ := by
    intro u v huv
    have hmem_of_lt3 : ∀ x : Fin 13, x.val < 3 → x ∈ C₃ := by
      intro x hx
      fin_cases x <;> simp_all [C₃]
    rcases huv with ⟨h1, _⟩ | ⟨h1, _⟩
    · exact Or.inl (hmem_of_lt3 u h1)
    · exact Or.inr (hmem_of_lt3 v h1)
  have h_le6 : ((univ \ C₃).filter (fun v => ∃ h ∈ C₃, k36Iso4Graph.Adj h v)).card ≤ 6 := by
    let S6 : Finset (Fin 13) := {3, 4, 5, 6, 7, 8}
    have hsub : (univ \ C₃).filter (fun v => ∃ h ∈ C₃, k36Iso4Graph.Adj h v) ⊆ S6 := by
      intro v hv
      rw [Finset.mem_filter] at hv
      rcases hv.2 with ⟨h, hhC, hadj⟩
      have hh_lt : h.val < 3 := by
        simp only [C₃, mem_insert, mem_singleton] at hhC
        rcases hhC with rfl | rfl | rfl <;> decide
      have hv_bounds : 3 ≤ v.val ∧ v.val < 9 := by
        rcases hadj with ⟨_, h2, h3⟩ | ⟨h1, _, _⟩
        · exact ⟨h2, h3⟩
        · omega
      fin_cases v <;> simp_all [S6]
    have hS6_card : S6.card ≤ 6 := by decide
    exact (Finset.card_le_card hsub).trans hS6_card
  exact evacuation_two_shuttle_solvable k36Iso4Graph C₃ hC_card hC_safe hvc h_le6

end PairExclusion
