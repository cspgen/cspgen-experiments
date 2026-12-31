import PairExclusion.TierA

/-!
# Slack Ladder Reduction & §7.2 Specification Audit (Q14)

Formalizes `can_ordered_kcross_slack` from §7.2 of
`experiments/summary/pair_exclusion_bipartite.md` and `experiments/pair_exclusion/structural/catalog_analysis.py`.

Key results:
1. `CanOrderedKCrossSlack`: faithful specification matching `catalog_analysis.py` (no
   spurious `Safe G s.left` check at `step = 2k - 1`).
2. `CanOrderedKCrossSlackDoc`: literal §7.2 specification (with the spurious `Safe G s.left`
   check at `step = 2k - 1`), and `slack_doc_bug_counterexample` (`Fin 2`, edge `0-1`, `C = 2`,
   `k = 1`, where `IsLmin` and `CanOrderedKCrossSlack` hold yet `CanOrderedKCrossSlackDoc` is FALSE).
3. `plan_of_canOrderedKCrossSlack`: soundness — `CanOrderedKCrossSlack G C k → ∃ p, Plan G C p ∧ p.length = 2 * k - 1`.
4. `canOrderedKCrossSlack_of_plan_fwdNonempty`: completeness up to `FwdNonempty` —
   any valid plan of length `2 * k - 1` (`1 ≤ k`) with nonempty forward crossings satisfies
   `CanOrderedKCrossSlack G C k` (because the Capacity Slack Lemma guarantees `retSum ≤ k * C - n`,
   so `rem_slack` never prunes a valid plan).
-/

namespace PairExclusion

open Finset

variable {V : Type*} [Fintype V] [DecidableEq V]

/-- Recursive state-space predicate matching `catalog_analysis.py` §7 / §7.2:
`stepsRem` is the number of crossings remaining (initially `2 * k - 1`),
`s` is the current puzzle state, and `remSlack` is the remaining return-cargo budget. -/
def CanKCrossSlackAux (G : SimpleGraph V) (C : ℕ) : ℕ → State V → ℕ → Prop
  | 0, s, _ => s.left = ∅ ∧ s.escL = false
  | 1, s, _ => s.escL = true ∧ s.left.card ≤ C
  | t + 2, s, remSlack =>
      if s.escL then
        ∃ S ⊆ s.left, 1 ≤ S.card ∧ S.card ≤ C ∧ Safe G (s.left \ S) ∧
          CanKCrossSlackAux G C (t + 1) (s.move S) remSlack
      else
        ∃ R ⊆ univ \ s.left, R.card ≤ C ∧ R.card ≤ remSlack ∧ Safe G ((univ \ s.left) \ R) ∧
          CanKCrossSlackAux G C (t + 1) (s.move R) (remSlack - R.card)

/-- Top-level `can_ordered_kcross_slack(k, C, slack = k*C - n)`. -/
def CanOrderedKCrossSlack (G : SimpleGraph V) (C k : ℕ) : Prop :=
  1 ≤ k ∧ CanKCrossSlackAux G C (2 * k - 1) State.init (k * C - Fintype.card V)

/-- Literal §7.2 doc version that erroneously adds `Safe G s.left` on the final crossing (`t = 1`). -/
def CanKCrossSlackDocAux (G : SimpleGraph V) (C : ℕ) : ℕ → State V → ℕ → Prop
  | 0, s, _ => s.left = ∅ ∧ s.escL = false
  | 1, s, _ => s.escL = true ∧ s.left.card ≤ C ∧ Safe G s.left
  | t + 2, s, remSlack =>
      if s.escL then
        ∃ S ⊆ s.left, 1 ≤ S.card ∧ S.card ≤ C ∧ Safe G (s.left \ S) ∧
          CanKCrossSlackDocAux G C (t + 1) (s.move S) remSlack
      else
        ∃ R ⊆ univ \ s.left, R.card ≤ C ∧ R.card ≤ remSlack ∧ Safe G ((univ \ s.left) \ R) ∧
          CanKCrossSlackDocAux G C (t + 1) (s.move R) (remSlack - R.card)

def CanOrderedKCrossSlackDoc (G : SimpleGraph V) (C k : ℕ) : Prop :=
  1 ≤ k ∧ CanKCrossSlackDocAux G C (2 * k - 1) State.init (k * C - Fintype.card V)

/-- Edge graph on `Fin 2` (`0 - 1`). -/
def edgeGraph2 : SimpleGraph (Fin 2) where
  Adj a b := (a = 0 ∧ b = 1) ∨ (a = 1 ∧ b = 0)
  symm := ⟨by intro a b h; tauto⟩
  loopless := ⟨by intro a h; rcases h with ⟨rfl, h⟩ | ⟨rfl, h⟩ <;> exact absurd h (by decide)⟩

/-- Bug in §7.2 step 3: requiring `Safe G left` at `t = 2k - 1` rejects a valid 1-crossing
plan where two conflicting objects cross together with the escort (`Fin 2`, edge `0-1`, `C = 2`). -/
theorem slack_doc_bug_counterexample :
    IsLmin edgeGraph2 2 1 ∧
    CanOrderedKCrossSlack edgeGraph2 2 1 ∧
    ¬ CanOrderedKCrossSlackDoc edgeGraph2 2 1 := by
  have hplan : Plan edgeGraph2 2 [univ] := by
    simp [Plan, Solves, Legal, State.init, State.here, State.move, Safe]
  have hLmin : IsLmin edgeGraph2 2 1 := by
    refine ⟨⟨[univ], hplan, by simp⟩, fun p hp => ?_⟩
    cases p with
    | nil => simp [Plan, Solves, State.init] at hp
    | cons _ _ => simp
  have hgood : CanOrderedKCrossSlack edgeGraph2 2 1 := by
    refine ⟨le_rfl, ?_⟩
    simp [CanKCrossSlackAux, State.init]
  have hbad : ¬ CanOrderedKCrossSlackDoc edgeGraph2 2 1 := by
    rintro ⟨_, _, _, hsafe⟩
    have hadj : edgeGraph2.Adj 0 1 := by simp [edgeGraph2]
    exact hsafe 0 (mem_univ 0) 1 (mem_univ 1) hadj
  exact ⟨hLmin, hgood, hbad⟩

/-! ## Soundness: `CanOrderedKCrossSlack` yields a valid plan of length `2k - 1` -/

lemma solves_of_canKCrossSlackAux (G : SimpleGraph V) (C : ℕ) :
    ∀ (t : ℕ) (s : State V) (remSlack : ℕ),
      1 ≤ t → t % 2 = (if s.escL then 1 else 0) →
      CanKCrossSlackAux G C t s remSlack →
      ∃ p, Solves G C s p ∧ p.length = t
  | 0, _, _, ht, _, _ => by omega
  | 1, s, _, _, _, ⟨hesc, hcard⟩ => by
      refine ⟨[s.left], ?_, by simp⟩
      simp only [Solves, Legal, State.here, State.move, hesc, ite_true, sdiff_self]
      exact ⟨⟨subset_refl _, hcard, fun u hu => by simp at hu⟩, rfl, trivial⟩
  | t + 2, s, remSlack, _, hpar, haux => by
      cases he : s.escL
      · simp only [CanKCrossSlackAux, he, Bool.false_eq_true, ↓reduceIte] at haux
        rcases haux with ⟨R, hRsub, hRcard, _, hRsafe, hnext⟩
        rw [he] at hpar
        simp only [Bool.false_eq_true, ↓reduceIte] at hpar
        have hpar' : (t + 1) % 2 = if (s.move R).escL then 1 else 0 := by
          rw [State.move_escL, he]
          simp only [Bool.not_false, ↓reduceIte]
          omega
        obtain ⟨p', hp', hlen'⟩ :=
          solves_of_canKCrossSlackAux G C (t + 1) (s.move R) (remSlack - R.card) (by omega) hpar' hnext
        refine ⟨R :: p', ⟨⟨?_, hRcard, ?_⟩, hp'⟩, by simp [hlen']⟩
        · simpa [State.here, he] using hRsub
        · simpa [State.here, he] using hRsafe
      · simp only [CanKCrossSlackAux, he, ↓reduceIte] at haux
        rcases haux with ⟨S, hSsub, _, hScard, hSsafe, hnext⟩
        rw [he] at hpar
        simp only [↓reduceIte] at hpar
        have hpar' : (t + 1) % 2 = if (s.move S).escL then 1 else 0 := by
          rw [State.move_escL, he]
          simp only [Bool.not_true, Bool.false_eq_true, ↓reduceIte]
          omega
        obtain ⟨p', hp', hlen'⟩ :=
          solves_of_canKCrossSlackAux G C (t + 1) (s.move S) remSlack (by omega) hpar' hnext
        refine ⟨S :: p', ⟨⟨?_, hScard, ?_⟩, hp'⟩, by simp [hlen']⟩
        · simpa [State.here, he] using hSsub
        · simpa [State.here, he] using hSsafe

theorem plan_of_canOrderedKCrossSlack (G : SimpleGraph V) (C k : ℕ)
    (h : CanOrderedKCrossSlack G C k) :
    ∃ p, Plan G C p ∧ p.length = 2 * k - 1 := by
  rcases h with ⟨hk, haux⟩
  exact solves_of_canKCrossSlackAux G C (2 * k - 1) State.init (k * C - Fintype.card V)
    (by omega) (by simp [State.init]; omega) haux

/-! ## Completeness up to `FwdNonempty` (exact gap of Q14) -/

lemma canKCrossSlackAux_of_solves (G : SimpleGraph V) (C : ℕ) :
    ∀ (s : State V) (p : List (Finset V)) (remSlack : ℕ),
      Solves G C s p → FwdNonempty s.escL p → retSum s.escL p ≤ remSlack →
      CanKCrossSlackAux G C p.length s remSlack
  | s, [], _, hs, _, _ => by
      simp only [Solves] at hs
      simp only [List.length_nil, CanKCrossSlackAux]
      exact ⟨hs.1, hs.2⟩
  | s, [S], _, hs, _, _ => by
      simp only [Solves] at hs
      rcases hs with ⟨⟨_, hScard, _⟩, hleft, hesc⟩
      have hs_esc : s.escL = true := by
        have h1 := State.move_escL s S
        rw [hesc] at h1
        cases h : s.escL
        · simp [h] at h1
        · rfl
      have hleft_sub : s.left ⊆ S := by
        intro x hx
        by_contra hnot
        have : x ∈ (s.move S).left := by
          simp [State.move, hs_esc, hx, hnot]
        rw [hleft] at this
        simp at this
      have hcard_le : s.left.card ≤ C := (Finset.card_le_card hleft_sub).trans hScard
      simp only [List.length_singleton, CanKCrossSlackAux]
      exact ⟨hs_esc, hcard_le⟩
  | s, S :: T :: p, remSlack, hs, hne, hret => by
      simp only [Solves] at hs
      rcases hs with ⟨⟨hsub, hcard, hsafe⟩, hs'⟩
      have hne' : FwdNonempty (s.move S).escL (T :: p) := by
        rw [State.move_escL]
        cases he : s.escL <;> simp_all [FwdNonempty]
      cases he : s.escL
      · -- escL = false (return crossing)
        rw [he] at hret
        rw [retSum] at hret
        have hS_le : S.card ≤ remSlack := by omega
        have hret' : retSum (s.move S).escL (T :: p) ≤ remSlack - S.card := by
          rw [State.move_escL, he]
          simp only [Bool.not_false]
          omega
        have ih := canKCrossSlackAux_of_solves G C (s.move S) (T :: p) (remSlack - S.card) hs' hne' hret'
        simp only [List.length_cons, CanKCrossSlackAux, he, Bool.false_eq_true, ↓reduceIte]
        refine ⟨S, ?_, hcard, hS_le, ?_, ih⟩
        · simpa [State.here, he] using hsub
        · simpa [State.here, he] using hsafe
      · -- escL = true (forward crossing)
        rw [he] at hne hret
        rw [FwdNonempty] at hne
        rw [retSum] at hret
        have hret' : retSum (s.move S).escL (T :: p) ≤ remSlack := by
          rw [State.move_escL, he]
          exact hret
        have ih := canKCrossSlackAux_of_solves G C (s.move S) (T :: p) remSlack hs' hne' hret'
        simp only [List.length_cons, CanKCrossSlackAux, he, ↓reduceIte]
        refine ⟨S, ?_, Finset.card_pos.mpr hne.1, hcard, ?_, ih⟩
        · simpa [State.here, he] using hsub
        · simpa [State.here, he] using hsafe

/-- Exact formal reduction of Q14 (Slack Ladder Principle):
Any valid plan of length `2k - 1` whose forward crossings are all nonempty automatically
satisfies `CanOrderedKCrossSlack G C k` (the `slack = kC - n` budget never prunes it). -/
theorem canOrderedKCrossSlack_of_plan_fwdNonempty (G : SimpleGraph V) (C k : ℕ)
    (p : List (Finset V)) (hp : Plan G C p) (hlen : p.length = 2 * k - 1)
    (hne : FwdNonempty true p) :
    CanOrderedKCrossSlack G C k := by
  have hk : 1 ≤ k := by
    have := solves_fwdCount_pos G C State.init p hp rfl
    have hrel := solves_fwdCount_rel G C State.init p hp
    simp only [State.init, ite_true] at hrel
    omega
  have hslack := plan_capacity_slack G C p hp
  have hrel := solves_fwdCount_rel G C State.init p hp
  simp only [State.init, ite_true, hlen] at hrel
  have hfc : fwdCount true p = k := by omega
  rw [hfc] at hslack
  refine ⟨hk, ?_⟩
  rw [← hlen]
  have hret : retSum (State.init (V := V)).escL p ≤ k * C - Fintype.card V := by
    simp only [State.init]
    rw [Nat.mul_comm C k] at hslack
    omega
  exact canKCrossSlackAux_of_solves G C State.init p (k * C - Fintype.card V) hp hne hret

/-! ## Q14 Partial Closures: `FwdNonempty` Elimination -/

lemma fwdNonempty_of_solves_safeRight (G : SimpleGraph V) (C : ℕ)
    (hnb : ¬ Bipartite G) :
    ∀ (s : State V) (p : List (Finset V)),
      Solves G C s p → (s.escL = true → Safe G (univ \ s.left)) → FwdNonempty s.escL p
  | _, [], _, _ => trivial
  | s, S :: p, hs, hright => by
      simp only [Solves] at hs
      rcases hs with ⟨⟨_, _, hsafe⟩, hs'⟩
      cases he : s.escL
      · simp only [FwdNonempty]
        have ih := fwdNonempty_of_solves_safeRight G C hnb (s.move S) p hs' (by
          intro _
          have hleft : univ \ (s.move S).left = s.here \ S := by
            ext x
            simp only [State.move, State.here, he, Bool.false_eq_true, ↓reduceIte,
              Finset.mem_sdiff, Finset.mem_univ, Finset.mem_union, true_and]
            tauto
          rw [hleft]
          exact hsafe)
        simpa [State.move_escL, he] using ih
      · simp only [FwdNonempty]
        refine ⟨?_, ?_⟩
        · by_contra hne
          rw [Finset.not_nonempty_iff_eq_empty] at hne
          subst hne
          have hL : Safe G s.left := by
            simpa [State.here, he] using hsafe
          exact hnb ⟨s.left, hL, hright he⟩
        · have ih := fwdNonempty_of_solves_safeRight G C hnb (s.move S) p hs' (by
            intro h
            rw [State.move_escL, he] at h
            simp at h)
          simpa [State.move_escL, he] using ih

/-- For any non-bipartite graph, every valid plan has nonempty forward crossings. -/
theorem fwdNonempty_of_not_bipartite (G : SimpleGraph V) (C : ℕ) (p : List (Finset V))
    (hnb : ¬ Bipartite G) (hp : Plan G C p) : FwdNonempty true p := by
  have h := fwdNonempty_of_solves_safeRight G C hnb State.init p hp (by
    intro _
    simp [State.init, Safe])
  simpa [State.init] using h

/-- For non-bipartite graphs, existence of a length `2k - 1` plan is equivalent to
`CanOrderedKCrossSlack G C k`. -/
theorem slack_ladder_of_not_bipartite (G : SimpleGraph V) (C k : ℕ)
    (hnb : ¬ Bipartite G) :
    (∃ p, Plan G C p ∧ p.length = 2 * k - 1) ↔ CanOrderedKCrossSlack G C k := by
  constructor
  · rintro ⟨p, hp, hlen⟩
    exact canOrderedKCrossSlack_of_plan_fwdNonempty G C k p hp hlen
      (fwdNonempty_of_not_bipartite G C p hnb hp)
  · exact plan_of_canOrderedKCrossSlack G C k

lemma plan_drop_head_empty (G : SimpleGraph V) (C : ℕ) (R : Finset V) (rest : List (Finset V))
    (hp : Plan G C (∅ :: R :: rest)) : Plan G C rest := by
  simp only [Plan, Solves] at hp
  rcases hp with ⟨_, ⟨hRsub, _, _⟩, hrest⟩
  have hR : R = ∅ := by
    rw [Finset.eq_empty_iff_forall_notMem]
    intro x hx
    have := hRsub hx
    simp [State.init, State.move, State.here] at this
  subst hR
  simpa [Plan, State.init, State.move] using hrest

lemma solves_drop_tail_empty (G : SimpleGraph V) (C : ℕ) :
    ∀ (s : State V) (p : List (Finset V)) (R : Finset V),
      Solves G C s (p ++ [R, ∅]) → Solves G C s p
  | s, [], R, hs => by
      have hpar := solves_length_parity G C s ([] ++ [R, ∅]) hs
      have he : s.escL = false := by
        cases h : s.escL <;> simp [h] at hpar ⊢
      simp only [List.nil_append, Solves] at hs
      rcases hs with ⟨_, _, hleft, _⟩
      have hzero : s.left = ∅ := by
        ext x
        have hx : x ∈ ((s.move R).move ∅).left ↔ x ∈ (∅ : Finset V) := by rw [hleft]
        simp only [State.move, he, Bool.false_eq_true, ↓reduceIte,
          Finset.sdiff_empty, Finset.mem_union, Finset.notMem_empty, iff_false, not_or] at hx
        simp [hx.1]
      simp [Solves, hzero, he]
  | s, S :: p, R, hs => by
      simp only [List.cons_append, Solves] at hs ⊢
      exact ⟨hs.1, solves_drop_tail_empty G C (s.move S) p R hs.2⟩

lemma solves_merge_empty_fwd (G : SimpleGraph V) (C : ℕ)
    (s : State V) (R₁ R₂ : Finset V) (rest : List (Finset V))
    (he : s.escL = false) (hcard : (R₁ ∪ R₂).card ≤ C)
    (hs : Solves G C s (R₁ :: ∅ :: R₂ :: rest)) :
    Solves G C s ((R₁ ∪ R₂) :: rest) := by
  simp only [Solves] at hs ⊢
  rcases hs with ⟨⟨hR₁sub, _, _⟩, _, ⟨hR₂sub, _, hR₂safe⟩, hrest⟩
  have hhere₁ : s.here = univ \ s.left := by simp [State.here, he]
  have hs₁ : s.move R₁ = ⟨s.left ∪ R₁, true⟩ := by simp [State.move, he]
  have hs₂ : (s.move R₁).move ∅ = ⟨s.left ∪ R₁, false⟩ := by
    rw [hs₁]
    simp [State.move]
  have hhere₂ : ((s.move R₁).move ∅).here = univ \ (s.left ∪ R₁) := by
    simp [hs₂, State.here]
  have hsub_union : R₁ ∪ R₂ ⊆ s.here := by
    rw [hhere₁]
    refine Finset.union_subset (by simpa [hhere₁] using hR₁sub) ?_
    intro x hx
    have hx2 : x ∈ univ \ (s.left ∪ R₁) := hhere₂ ▸ hR₂sub hx
    simp only [Finset.mem_sdiff, Finset.mem_univ, Finset.mem_union, true_and, not_or] at hx2 ⊢
    exact hx2.1
  have hsafe_union : Safe G (s.here \ (R₁ ∪ R₂)) := by
    have heq : s.here \ (R₁ ∪ R₂) = ((s.move R₁).move ∅).here \ R₂ := by
      rw [hhere₁, hhere₂]
      ext x
      simp only [Finset.mem_sdiff, Finset.mem_univ, Finset.mem_union, true_and]
      tauto
    rw [heq]
    exact hR₂safe
  have hmove_eq : s.move (R₁ ∪ R₂) = ((s.move R₁).move ∅).move R₂ := by
    rw [hs₂]
    simp [State.move, he, Finset.union_assoc]
  rw [hmove_eq]
  exact ⟨⟨hsub_union, hcard, hsafe_union⟩, hrest⟩

lemma plan_merge_second_empty (G : SimpleGraph V) (C : ℕ)
    (F₁ R₁ R₂ : Finset V) (rest : List (Finset V))
    (hp : Plan G C (F₁ :: R₁ :: ∅ :: R₂ :: rest)) :
    Plan G C (F₁ :: (R₁ ∪ R₂) :: rest) := by
  simp only [Plan, Solves] at hp ⊢
  rcases hp with ⟨hF₁, hs⟩
  refine ⟨hF₁, solves_merge_empty_fwd G C (State.init.move F₁) R₁ R₂ rest ?_ ?_ hs⟩
  · simp [State.init, State.move]
  · rcases hs with ⟨⟨hR₁sub, _, _⟩, _, ⟨hR₂sub, _, _⟩, _⟩
    have hsub : R₁ ∪ R₂ ⊆ F₁ := by
      refine Finset.union_subset ?_ ?_
      · intro x hx
        have := hR₁sub hx
        simpa [State.init, State.move, State.here] using this
      · intro x hx
        have := hR₂sub hx
        simp [State.init, State.move, State.here] at this
        exact this.1
    exact (Finset.card_le_card hsub).trans hF₁.2.1

lemma solves_merge_penult_empty (G : SimpleGraph V) (C : ℕ)
    (s : State V) (R_a R_b F_k : Finset V)
    (hs : Solves G C s [R_a, ∅, R_b, F_k]) :
    Solves G C s [R_a ∪ R_b, F_k] := by
  have hpar := solves_length_parity G C s [R_a, ∅, R_b, F_k] hs
  have he : s.escL = false := by
    cases h : s.escL <;> simp [h] at hpar ⊢
  refine solves_merge_empty_fwd G C s R_a R_b [F_k] he ?_ hs
  simp only [Solves] at hs
  rcases hs with ⟨_, _, _, ⟨_, hFcard, _⟩, hleft, _⟩
  have hsub : R_a ∪ R_b ⊆ F_k := by
    intro x hx
    have hx_in : x ∈ (((s.move R_a).move ∅).move R_b).left := by
      simp only [State.move, he, Bool.false_eq_true, ↓reduceIte, Finset.sdiff_empty,
        Finset.mem_union]
      rcases Finset.mem_union.mp hx with h | h
      · exact Or.inl (Or.inr h)
      · exact Or.inr h
    by_contra hxF
    have : x ∈ ((((s.move R_a).move ∅).move R_b).move F_k).left := by
      have he3 : (((s.move R_a).move ∅).move R_b).escL = true := by
        simp [State.move_escL, he]
      rw [State.move]
      simp only [he3, ↓reduceIte, Finset.mem_sdiff]
      exact ⟨hx_in, hxF⟩
    rw [hleft] at this
    simp at this
  exact (Finset.card_le_card hsub).trans hFcard

/-- For `1 ≤ |V|`, any minimal plan of length `L ≤ 7` has all forward crossings nonempty. -/
theorem fwdNonempty_of_isLmin_le_seven (G : SimpleGraph V) (C L : ℕ)
    (hn : 1 ≤ Fintype.card V) (hL : IsLmin G C L) (hLe : L ≤ 7)
    (p : List (Finset V)) (hp : Plan G C p) (hlen : p.length = L) :
    FwdNonempty true p := by
  have hodd := plan_length_odd G C p hp
  have hcases : p.length = 1 ∨ p.length = 3 ∨ p.length = 5 ∨ p.length = 7 := by omega
  rcases hcases with h1 | h3 | h5 | h7
  · rcases p with _ | ⟨F₁, _ | _⟩ <;> simp at h1
    simp only [FwdNonempty, and_true]
    by_contra hne
    rw [Finset.not_nonempty_iff_eq_empty] at hne
    subst hne
    simp only [Plan, Solves, State.init, State.move] at hp
    have huniv : (univ : Finset V) = ∅ := by simpa using hp.2.1
    have hcard : Fintype.card V = 0 := by rw [← Finset.card_univ, huniv, Finset.card_empty]
    omega
  · rcases p with _ | ⟨F₁, _ | ⟨R₁, _ | ⟨F₂, _ | _⟩⟩⟩ <;> simp at h3
    simp only [FwdNonempty, and_true]
    refine ⟨?_, ?_⟩
    · by_contra hne
      rw [Finset.not_nonempty_iff_eq_empty] at hne
      subst hne
      have hle := hL.2 [F₂] (plan_drop_head_empty G C R₁ [F₂] hp)
      simp at hle hlen; omega
    · by_contra hne
      rw [Finset.not_nonempty_iff_eq_empty] at hne
      subst hne
      have hp' : Plan G C [F₁] := solves_drop_tail_empty G C State.init [F₁] R₁ hp
      have hle := hL.2 [F₁] hp'
      simp at hle hlen; omega
  · rcases p with _ | ⟨F₁, _ | ⟨R₁, _ | ⟨F₂, _ | ⟨R₂, _ | ⟨F₃, _ | _⟩⟩⟩⟩⟩ <;> simp at h5
    simp only [FwdNonempty, and_true]
    refine ⟨?_, ?_, ?_⟩
    · by_contra hne
      rw [Finset.not_nonempty_iff_eq_empty] at hne
      subst hne
      have hle := hL.2 [F₂, R₂, F₃] (plan_drop_head_empty G C R₁ [F₂, R₂, F₃] hp)
      simp at hle hlen; omega
    · by_contra hne
      rw [Finset.not_nonempty_iff_eq_empty] at hne
      subst hne
      have hle := hL.2 [F₁, R₁ ∪ R₂, F₃] (plan_merge_second_empty G C F₁ R₁ R₂ [F₃] hp)
      simp at hle hlen; omega
    · by_contra hne
      rw [Finset.not_nonempty_iff_eq_empty] at hne
      subst hne
      have hp' : Plan G C [F₁, R₁, F₂] :=
        solves_drop_tail_empty G C State.init [F₁, R₁, F₂] R₂ hp
      have hle := hL.2 [F₁, R₁, F₂] hp'
      simp at hle hlen; omega
  · rcases p with _ | ⟨F₁, _ | ⟨R₁, _ | ⟨F₂, _ | ⟨R₂, _ | ⟨F₃, _ | ⟨R₃, _ | ⟨F₄, _ | _⟩⟩⟩⟩⟩⟩⟩ <;>
      simp at h7
    simp only [FwdNonempty, and_true]
    refine ⟨?_, ?_, ?_, ?_⟩
    · by_contra hne
      rw [Finset.not_nonempty_iff_eq_empty] at hne
      subst hne
      have hle := hL.2 [F₂, R₂, F₃, R₃, F₄] (plan_drop_head_empty G C R₁ [F₂, R₂, F₃, R₃, F₄] hp)
      simp at hle hlen; omega
    · by_contra hne
      rw [Finset.not_nonempty_iff_eq_empty] at hne
      subst hne
      have hle := hL.2 [F₁, R₁ ∪ R₂, F₃, R₃, F₄]
        (plan_merge_second_empty G C F₁ R₁ R₂ [F₃, R₃, F₄] hp)
      simp at hle hlen; omega
    · by_contra hne
      rw [Finset.not_nonempty_iff_eq_empty] at hne
      subst hne
      have hp' : Plan G C [F₁, R₁, F₂, R₂ ∪ R₃, F₄] := by
        simp only [Plan, Solves] at hp ⊢
        rcases hp with ⟨hF₁, hR₁, hF₂, htail⟩
        exact ⟨hF₁, hR₁, hF₂, solves_merge_penult_empty G C _ R₂ R₃ F₄ htail⟩
      have hle := hL.2 [F₁, R₁, F₂, R₂ ∪ R₃, F₄] hp'
      simp at hle hlen; omega
    · by_contra hne
      rw [Finset.not_nonempty_iff_eq_empty] at hne
      subst hne
      have hp' : Plan G C [F₁, R₁, F₂, R₂, F₃] :=
        solves_drop_tail_empty G C State.init [F₁, R₁, F₂, R₂, F₃] R₃ hp
      have hle := hL.2 [F₁, R₁, F₂, R₂, F₃] hp'
      simp at hle hlen; omega

/-- For `1 ≤ |V|` and `1 ≤ k ≤ 4` (`2k - 1 ≤ 7`), `IsLmin G C (2 * k - 1)` is characterized
by `CanOrderedKCrossSlack G C k` holding while `CanOrderedKCrossSlack G C j` fails for all `j < k`. -/
theorem slack_ladder_le_seven (G : SimpleGraph V) (C k : ℕ)
    (hn : 1 ≤ Fintype.card V) (hk1 : 1 ≤ k) (hk4 : k ≤ 4) :
    IsLmin G C (2 * k - 1) ↔
      CanOrderedKCrossSlack G C k ∧ ∀ j < k, ¬ CanOrderedKCrossSlack G C j := by
  constructor
  · intro hL
    refine ⟨?_, ?_⟩
    · rcases hL.1 with ⟨p, hp, hlen⟩
      have hne := fwdNonempty_of_isLmin_le_seven G C (2 * k - 1) hn hL (by omega) p hp hlen
      exact canOrderedKCrossSlack_of_plan_fwdNonempty G C k p hp hlen hne
    · intro j hj hcan
      rcases plan_of_canOrderedKCrossSlack G C j hcan with ⟨q, hq, hqlen⟩
      have hle := hL.2 q hq
      omega
  · rintro ⟨hcan, hnone⟩
    rcases plan_of_canOrderedKCrossSlack G C k hcan with ⟨p, hp, hlen⟩
    refine ⟨⟨p, hp, hlen⟩, fun q hq => ?_⟩
    by_contra hlt
    push Not at hlt
    classical
    have hex : ∃ m, ∃ r : List (Finset V), Plan G C r ∧ r.length = m :=
      ⟨q.length, q, hq, rfl⟩
    let L₀ := Nat.find hex
    have hL₀_spec : ∃ r : List (Finset V), Plan G C r ∧ r.length = L₀ := Nat.find_spec hex
    have hL₀_min : ∀ r : List (Finset V), Plan G C r → L₀ ≤ r.length :=
      fun r hr => Nat.find_min' hex ⟨r, hr, rfl⟩
    have hL₀_isLmin : IsLmin G C L₀ := ⟨hL₀_spec, hL₀_min⟩
    have hL₀_le_q : L₀ ≤ q.length := Nat.find_min' hex ⟨q, hq, rfl⟩
    have hL₀_lt : L₀ < 2 * k - 1 := lt_of_le_of_lt hL₀_le_q hlt
    have hL₀_odd := lmin_odd G C L₀ hL₀_isLmin
    let j := (L₀ + 1) / 2
    have hj_lt : j < k := by omega
    have hL₀_eq : L₀ = 2 * j - 1 := by omega
    rcases hL₀_spec with ⟨r, hr, hrlen⟩
    have hne := fwdNonempty_of_isLmin_le_seven G C L₀ hn hL₀_isLmin (by omega) r hr hrlen
    have hcan_j := canOrderedKCrossSlack_of_plan_fwdNonempty G C j r hr (hrlen.trans hL₀_eq) hne
    exact hnone j hj_lt hcan_j

end PairExclusion
