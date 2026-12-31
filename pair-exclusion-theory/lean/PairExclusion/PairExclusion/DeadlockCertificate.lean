import PairExclusion.CsorbaSmallBoat
import PairExclusion.SlackLadder

/-!
# Deadlock certificates, a general core test, and the fifth Slack Ladder rung

Main results:
1. `deadlock_certificate_sound`: a flow certificate that meets the conditions checked by
   `verify_alcuin_deadlock_certificate` in `theories/pair_exclusion/prefilter.py` proves that the
   graph is unsolvable at capacity `τ`. The graph need not be bipartite.
2. `deadlock_iff_mincut`: on bipartite graphs the min-cut condition is exact.
3. `csorba_core_necessary`: the Csorba inequality for an independent core of any size that need
   not cover the graph.
4. `tier3_needs_independent_core`, `naive_score_counterexample`: two rules that look sound but fail.
5. `lmin_nine_of_lowest_rung_five`: if the lowest passing rung is `k = 5`, then `L_min = 9`.

Not covered: these theorems are about the mathematical conditions, not the Python code. JSON
parsing, the search for the cover `Y`, and the max-flow solver (max-flow = min-cut) are not
formalized.
-/

namespace PairExclusion

open Finset

/-! ## Weak duality for finite flows -/

/-- `f` is an `s`-`t` flow of value `val` within capacities `cap`: the conditions checked by
`_accumulate_pair_flow_edges` and `_check_flow_conservation` in `prefilter.py`. -/
structure IsFlow {N : Type*} [Fintype N] (cap : N → N → ℕ) (s t : N) (f : N → N → ℕ)
    (val : ℕ) : Prop where
  le_cap : ∀ u v, f u v ≤ cap u v
  src_out : ∑ v, f s v = val
  src_in : ∑ u, f u s = 0
  snk_in : ∑ u, f u t = val
  snk_out : ∑ v, f t v = 0
  conserve : ∀ n, n ≠ s → n ≠ t → ∑ u, f u n = ∑ v, f n v

/-- Capacity of the cut with source side `S`. -/
def cutCap {N : Type*} [Fintype N] [DecidableEq N] (cap : N → N → ℕ) (S : Finset N) : ℕ :=
  ∑ u ∈ S, ∑ v ∈ Sᶜ, cap u v

/-- Weak duality: a flow is at most any cut. -/
theorem IsFlow.le_cutCap {N : Type*} [Fintype N] [DecidableEq N] {cap : N → N → ℕ} {s t : N}
    {f : N → N → ℕ} {val : ℕ} (hf : IsFlow cap s t f val) {S : Finset N}
    (hs : s ∈ S) (ht : t ∉ S) : val ≤ cutCap cap S := by
  have hbal : ∑ u ∈ S, ∑ v, f u v = val + ∑ u ∈ S, ∑ v, f v u := by
    rw [← Finset.add_sum_erase S _ hs, ← Finset.add_sum_erase S (fun u => ∑ v, f v u) hs,
      hf.src_out, hf.src_in, zero_add]
    congr 1
    refine Finset.sum_congr rfl fun n hn => (hf.conserve n (Finset.ne_of_mem_erase hn) ?_).symm
    rintro rfl
    exact ht (Finset.mem_of_mem_erase hn)
  have hout : ∑ u ∈ S, ∑ v, f u v = ∑ u ∈ S, ∑ v ∈ S, f u v + ∑ u ∈ S, ∑ v ∈ Sᶜ, f u v := by
    rw [← Finset.sum_add_distrib]
    exact Finset.sum_congr rfl fun u _ => (Finset.sum_add_sum_compl S _).symm
  have hin : ∑ u ∈ S, ∑ v ∈ S, f u v ≤ ∑ u ∈ S, ∑ v, f v u := by
    rw [Finset.sum_comm]
    exact Finset.sum_le_sum fun u _ => Finset.sum_le_univ_sum_of_nonneg fun _ => Nat.zero_le _
  have hcap : ∑ u ∈ S, ∑ v ∈ Sᶜ, f u v ≤ cutCap cap S :=
    Finset.sum_le_sum fun u _ => Finset.sum_le_sum fun v _ => hf.le_cap u v
  omega

/-! ## The Section 7.2 network -/

/-- Nodes of the network built by `_build_csorba_flow_network`. -/
inductive FlowNode (V : Type*) where
  | src | snk
  | A (y : V) | B (y : V) | C (x : V) | D (x : V)
  deriving DecidableEq, Fintype

variable {V : Type*} [Fintype V] [DecidableEq V]

/-- Capacities for the pinned pair `(y1, y2)`, as in `_build_pair_capacity_map`. -/
def pairCap (G : SimpleGraph V) [DecidableRel G.Adj] (Y : Finset V) (inf : ℕ) (y1 y2 : V) :
    FlowNode V → FlowNode V → ℕ
  | .src, .A y => if y ∈ Y then (if y = y1 then inf else 1) else 0
  | .B y, .snk => if y ∈ Y then (if y = y2 then inf else 1) else 0
  | .A y, .C x => if y ∈ Y ∧ G.Adj y x then inf else 0
  | .D x, .B y => if y ∈ Y ∧ G.Adj y x then inf else 0
  | .C x, .D x' => if x = x' ∧ x ∉ Y then 1 else 0
  | _, _ => 0

omit [DecidableEq V] in
lemma FlowNode.sum_eq (g : FlowNode V → ℕ) :
    ∑ n, g n = g .src + g .snk + ∑ y, g (.A y) + ∑ y, g (.B y) + ∑ x, g (.C x) + ∑ x, g (.D x) := by
  rw [← (FlowNode.proxyTypeEquiv V).sum_comp g]
  simp only [Fintype.sum_sum_type, Finset.univ_unique, Finset.sum_singleton]
  simp only [← add_assoc]
  rfl

/-- The capacity of a cut in the pair network, arc class by arc class. -/
lemma cutCap_pairCap (G : SimpleGraph V) [DecidableRel G.Adj] (Y : Finset V) (inf : ℕ) (y1 y2 : V)
    (S : Finset (FlowNode V)) (hs : .src ∈ S) (ht : .snk ∉ S) :
    cutCap (pairCap G Y inf y1 y2) S =
      (∑ y ∈ Y with .A y ∉ S, if y = y1 then inf else 1) +
      (∑ y ∈ Y with .B y ∈ S, if y = y2 then inf else 1) +
      (∑ y, ∑ x, if .A y ∈ S ∧ .C x ∉ S ∧ y ∈ Y ∧ G.Adj y x then inf else 0) +
      (∑ x, ∑ y, if .D x ∈ S ∧ .B y ∉ S ∧ y ∈ Y ∧ G.Adj y x then inf else 0) +
      #{x ∈ univ \ Y | .C x ∈ S ∧ .D x ∉ S} := by
  have h : cutCap (pairCap G Y inf y1 y2) S =
      ∑ u, ∑ v, if u ∈ S ∧ v ∉ S then pairCap G Y inf y1 y2 u v else 0 := by
    simp only [cutCap, ite_and, Finset.sum_ite_irrel, Finset.sum_const_zero]
    rw [← Finset.sum_filter, show univ.filter (· ∈ S) = S by ext; simp]
    refine Finset.sum_congr rfl fun u _ => ?_
    rw [← Finset.sum_filter]
    exact Finset.sum_congr (by ext; simp) fun _ _ => rfl
  rw [h]
  simp only [FlowNode.sum_eq, pairCap, hs, ht]
  simp
  have e1 : (∑ y ∈ Y with .A y ∉ S, if y = y1 then inf else 1) =
      ∑ y, if .A y ∈ S then 0 else if y ∈ Y then if y = y1 then inf else 1 else 0 := by
    rw [Finset.sum_filter, ← Finset.sum_subset (Finset.subset_univ Y)
      (fun y _ hy => by simp [hy])]
    exact Finset.sum_congr rfl fun y hy => by by_cases h : FlowNode.A y ∈ S <;> simp [h, hy]
  have e2 : (∑ y ∈ Y with .B y ∈ S, if y = y2 then inf else 1) =
      ∑ y, if .B y ∈ S then if y ∈ Y then if y = y2 then inf else 1 else 0 else 0 := by
    rw [Finset.sum_filter, ← Finset.sum_subset (Finset.subset_univ Y)
      (fun y _ hy => by simp [hy])]
    exact Finset.sum_congr rfl fun y hy => by simp [hy]
  have e5 : #{x ∈ univ \ Y | .C x ∈ S ∧ .D x ∉ S} =
      ∑ x, ∑ x', if .C x ∈ S ∧ .D x' ∉ S then if x = x' ∧ x ∉ Y then 1 else 0 else 0 := by
    rw [Finset.card_filter, ← Finset.sum_subset (Finset.subset_univ (univ \ Y))
      (fun x _ hx => by
        have : x ∈ Y := by simpa using hx
        simp [this])]
    refine Finset.sum_congr rfl fun x hx => ?_
    have hxY : x ∉ Y := by simpa using hx
    rw [Finset.sum_eq_single x (fun x' _ hne => by simp [Ne.symm hne]) (by simp)]
    simp [hxY]
  simp only [e1, e2, e5, ← ite_and, and_assoc]
  ring

/-- Neighbours of `T` outside the cover `Y`; the set used in `csorba_unique_independent_mvc_iff`. -/
abbrev outNbr (G : SimpleGraph V) [DecidableRel G.Adj] (Y T : Finset V) : Finset V :=
  (univ \ Y).filter (fun x => ∃ y ∈ T, G.Adj y x)

/-- The cut that belongs to `(Y1, Y2)` has capacity `2|Y| - |Y1| - |Y2| + |N(Y1) ∩ N(Y2)|`. -/
lemma exists_cut_le (G : SimpleGraph V) [DecidableRel G.Adj] (Y : Finset V) (inf : ℕ) {y1 y2 : V}
    {Y1 Y2 : Finset V} (h1 : Y1 ⊆ Y) (h2 : Y2 ⊆ Y) (hy1 : y1 ∈ Y1) (hy2 : y2 ∈ Y2) :
    ∃ S : Finset (FlowNode V), .src ∈ S ∧ .snk ∉ S ∧
      cutCap (pairCap G Y inf y1 y2) S + #Y1 + #Y2 ≤ 2 * #Y + #(outNbr G Y Y1 ∩ outNbr G Y Y2) := by
  classical
  let P : FlowNode V → Prop
    | .src => True
    | .snk => False
    | .A y => y ∈ Y1
    | .B y => y ∉ Y2
    | .C x => ∃ y ∈ Y1, G.Adj y x
    | .D x => (∃ y ∈ Y1, G.Adj y x) ∧ ¬ ∃ y ∈ Y2, G.Adj y x
  refine ⟨univ.filter P, by simp [P], by simp [P], ?_⟩
  rw [cutCap_pairCap G Y inf y1 y2 _ (by simp [P]) (by simp [P])]
  simp only [mem_filter, mem_univ, true_and, P]
  have e1 : (∑ y ∈ Y with y ∉ Y1, if y = y1 then inf else 1) = #(Y \ Y1) := by
    rw [Finset.card_eq_sum_ones, Finset.sdiff_eq_filter]
    refine Finset.sum_congr rfl fun y hy => ite_eq_right ?_
    rintro rfl
    exact (mem_filter.mp hy).2 hy1
  have e2 : (∑ y ∈ Y with y ∉ Y2, if y = y2 then inf else 1) = #(Y \ Y2) := by
    rw [Finset.card_eq_sum_ones, Finset.sdiff_eq_filter]
    refine Finset.sum_congr rfl fun y hy => ite_eq_right ?_
    rintro rfl
    exact (mem_filter.mp hy).2 hy2
  have e3 : (∑ y, ∑ x, if y ∈ Y1 ∧ (¬ ∃ z ∈ Y1, G.Adj z x) ∧ y ∈ Y ∧ G.Adj y x then inf else 0)
      = 0 :=
    Finset.sum_eq_zero fun y _ => Finset.sum_eq_zero fun x _ =>
      ite_eq_right fun h => h.2.1 ⟨y, h.1, h.2.2.2⟩
  have e4 : (∑ x, ∑ y, if ((∃ z ∈ Y1, G.Adj z x) ∧ ¬ ∃ z ∈ Y2, G.Adj z x) ∧ ¬ y ∉ Y2 ∧ y ∈ Y ∧
      G.Adj y x then inf else 0) = 0 :=
    Finset.sum_eq_zero fun x _ => Finset.sum_eq_zero fun y _ =>
      ite_eq_right fun h => h.1.2 ⟨y, not_not.mp h.2.1, h.2.2.2⟩
  have e5 : #{x ∈ univ \ Y | (∃ y ∈ Y1, G.Adj y x) ∧
      ¬ ((∃ y ∈ Y1, G.Adj y x) ∧ ¬ ∃ y ∈ Y2, G.Adj y x)} ≤ #(outNbr G Y Y1 ∩ outNbr G Y Y2) := by
    refine Finset.card_le_card fun x hx => ?_
    simp only [outNbr, mem_filter, mem_inter] at hx ⊢
    obtain ⟨hx, ha, hb⟩ := hx
    exact ⟨⟨hx, ha⟩, hx, by_contra fun h => hb ⟨ha, h⟩⟩
  have c1 := Finset.card_sdiff_add_card_eq_card h1
  have c2 := Finset.card_sdiff_add_card_eq_card h2
  rw [e1, e2, e3, e4]
  omega

/-- Conversely, a cut below `inf` yields a pair `(Y1, Y2)` that is at least as good. -/
lemma exists_pair_of_cut (G : SimpleGraph V) [DecidableRel G.Adj] (Y : Finset V) (inf : ℕ)
    {y1 y2 : V} (hy1 : y1 ∈ Y) (hy2 : y2 ∈ Y) (S : Finset (FlowNode V))
    (hs : .src ∈ S) (ht : .snk ∉ S) (hlt : cutCap (pairCap G Y inf y1 y2) S < inf) :
    ∃ Y1 ⊆ Y, ∃ Y2 ⊆ Y, y1 ∈ Y1 ∧ y2 ∈ Y2 ∧
      2 * #Y + #(outNbr G Y Y1 ∩ outNbr G Y Y2) ≤
        cutCap (pairCap G Y inf y1 y2) S + #Y1 + #Y2 := by
  rw [cutCap_pairCap G Y inf y1 y2 S hs ht] at hlt ⊢
  have hA : FlowNode.A y1 ∈ S := by
    by_contra h
    have := Finset.single_le_sum (f := fun y => if y = y1 then inf else 1)
      (fun _ _ => Nat.zero_le _) (show y1 ∈ Y.filter (.A · ∉ S) from mem_filter.mpr ⟨hy1, h⟩)
    simp only [ite_true] at this
    omega
  have hB : FlowNode.B y2 ∉ S := by
    intro h
    have := Finset.single_le_sum (f := fun y => if y = y2 then inf else 1)
      (fun _ _ => Nat.zero_le _) (show y2 ∈ Y.filter (.B · ∈ S) from mem_filter.mpr ⟨hy2, h⟩)
    simp only [ite_true] at this
    omega
  have hAC : ∀ y x, FlowNode.A y ∈ S → y ∈ Y → G.Adj y x → FlowNode.C x ∈ S := by
    intro y x h hy hadj
    by_contra hc
    have a := Finset.single_le_sum (f := fun y => ∑ x, if FlowNode.A y ∈ S ∧ FlowNode.C x ∉ S ∧
      y ∈ Y ∧ G.Adj y x then inf else 0) (fun _ _ => Nat.zero_le _) (mem_univ y)
    have b := Finset.single_le_sum (f := fun x => if FlowNode.A y ∈ S ∧ FlowNode.C x ∉ S ∧
      y ∈ Y ∧ G.Adj y x then inf else 0) (fun _ _ => Nat.zero_le _) (mem_univ x)
    simp only [h, hc, hy, hadj, not_false_eq_true, and_self, ite_true] at a b
    omega
  have hDB : ∀ y x, FlowNode.B y ∉ S → y ∈ Y → G.Adj y x → FlowNode.D x ∉ S := by
    intro y x h hy hadj hc
    have a := Finset.single_le_sum (f := fun x => ∑ y, if FlowNode.D x ∈ S ∧ FlowNode.B y ∉ S ∧
      y ∈ Y ∧ G.Adj y x then inf else 0) (fun _ _ => Nat.zero_le _) (mem_univ x)
    have b := Finset.single_le_sum (f := fun y => if FlowNode.D x ∈ S ∧ FlowNode.B y ∉ S ∧
      y ∈ Y ∧ G.Adj y x then inf else 0) (fun _ _ => Nat.zero_le _) (mem_univ y)
    simp only [h, hc, hy, hadj, not_false_eq_true, and_self, ite_true] at a b
    omega
  refine ⟨{y ∈ Y | .A y ∈ S}, filter_subset _ _, {y ∈ Y | .B y ∉ S}, filter_subset _ _,
    mem_filter.mpr ⟨hy1, hA⟩, mem_filter.mpr ⟨hy2, hB⟩, ?_⟩
  have e1 : (∑ y ∈ Y with .A y ∉ S, if y = y1 then inf else 1) = #{y ∈ Y | .A y ∉ S} := by
    rw [Finset.card_eq_sum_ones]
    refine Finset.sum_congr rfl fun y hy => ite_eq_right ?_
    rintro rfl
    exact (mem_filter.mp hy).2 hA
  have e2 : (∑ y ∈ Y with .B y ∈ S, if y = y2 then inf else 1) = #{y ∈ Y | .B y ∈ S} := by
    rw [Finset.card_eq_sum_ones]
    refine Finset.sum_congr rfl fun y hy => ite_eq_right ?_
    rintro rfl
    exact hB (mem_filter.mp hy).2
  have e5 : #(outNbr G Y {y ∈ Y | .A y ∈ S} ∩ outNbr G Y {y ∈ Y | .B y ∉ S}) ≤
      #{x ∈ univ \ Y | .C x ∈ S ∧ .D x ∉ S} := by
    refine Finset.card_le_card fun x hx => ?_
    simp only [outNbr, mem_filter, mem_inter] at hx ⊢
    obtain ⟨⟨hx, y, ⟨hy, hyS⟩, ha⟩, _, z, ⟨hz, hzS⟩, hb⟩ := hx
    exact ⟨hx, hAC y x hyS hy ha, hDB z x hzS hz hb⟩
  have c1 := Finset.card_filter_add_card_filter_not (s := Y) (fun y => FlowNode.A y ∈ S)
  have c2 := Finset.card_filter_add_card_filter_not (s := Y) (fun y => FlowNode.B y ∈ S)
  rw [e1, e2]
  omega

/-! ## Certificate soundness -/

/-- An independent vertex cover `Y` in which every nonempty `T` has more than `|T|` outside
neighbours is the unique minimum vertex cover. -/
theorem isTau_unique_of_strict_hall (G : SimpleGraph V) [DecidableRel G.Adj] (Y : Finset V)
    (hvc : IsVC G Y) (hHall : ∀ T ⊆ Y, T.Nonempty → #T < #(outNbr G Y T)) :
    IsTau G #Y ∧ ∀ K, IsVC G K → #K = #Y → K = Y := by
  have key : ∀ K, IsVC G K → K ≠ Y → #Y < #K := by
    intro K hK hne
    rcases (Y \ K).eq_empty_or_nonempty with h | h
    · exact Finset.card_lt_card ((sdiff_eq_empty_iff_subset.mp h).ssubset_of_ne hne.symm)
    · have hsub : outNbr G Y (Y \ K) ⊆ K \ Y := by
        intro x hx
        simp only [outNbr, mem_filter, mem_sdiff, mem_univ, true_and] at hx ⊢
        obtain ⟨hxY, y, ⟨_, hyK⟩, hadj⟩ := hx
        exact ⟨(hK y x hadj).resolve_left hyK, hxY⟩
      have h1 := hHall _ sdiff_subset h
      have h2 := Finset.card_le_card hsub
      have h3 := Finset.card_sdiff_add_card_inter Y K
      have h4 := Finset.card_sdiff_add_card_inter K Y
      rw [Finset.inter_comm] at h4
      omega
  refine ⟨⟨⟨Y, hvc, rfl⟩, fun K hK => ?_⟩, fun K hK hc => ?_⟩
  · by_cases h : K = Y
    · rw [h]
    · exact (key K hK h).le
  · by_contra h
    exact absurd (key K hK h) (by omega)

/-- If every pinned pair has all its cuts at `2τ + 1` or more, in one of the two orders, then every
pair of nonempty subsets of `Y` has `|Y1| + |Y2| < |N(Y1) ∩ N(Y2)|`. -/
lemma lt_inter_of_cuts (G : SimpleGraph V) [DecidableRel G.Adj] (inf : ℕ) (Y : Finset V)
    (hcut : ∀ y1 ∈ Y, ∀ y2 ∈ Y,
      (∀ S : Finset (FlowNode V), .src ∈ S → .snk ∉ S →
        2 * #Y + 1 ≤ cutCap (pairCap G Y inf y1 y2) S) ∨
      (∀ S : Finset (FlowNode V), .src ∈ S → .snk ∉ S →
        2 * #Y + 1 ≤ cutCap (pairCap G Y inf y2 y1) S)) :
    ∀ Y1 ⊆ Y, ∀ Y2 ⊆ Y, Y1.Nonempty → Y2.Nonempty →
      #Y1 + #Y2 < #(outNbr G Y Y1 ∩ outNbr G Y Y2) := by
  rintro Y1 h1 Y2 h2 ⟨y1, hy1⟩ ⟨y2, hy2⟩
  rcases hcut y1 (h1 hy1) y2 (h2 hy2) with h | h
  · obtain ⟨S, hs, ht, hle⟩ := exists_cut_le G Y inf h1 h2 hy1 hy2
    have := h S hs ht
    omega
  · obtain ⟨S, hs, ht, hle⟩ := exists_cut_le G Y inf h2 h1 hy2 hy1
    have := h S hs ht
    rw [Finset.inter_comm] at hle
    omega

/-- Cut form of soundness: also yields that `Y` is the unique minimum vertex cover. -/
theorem deadlock_of_cuts (G : SimpleGraph V) [DecidableRel G.Adj] (τ inf : ℕ) (Y : Finset V)
    (hτ : 1 ≤ τ) (hvc : IsVC G Y) (hcard : #Y = τ) (hsafe : Safe G Y)
    (hcut : ∀ y1 ∈ Y, ∀ y2 ∈ Y,
      (∀ S : Finset (FlowNode V), .src ∈ S → .snk ∉ S →
        2 * τ + 1 ≤ cutCap (pairCap G Y inf y1 y2) S) ∨
      (∀ S : Finset (FlowNode V), .src ∈ S → .snk ∉ S →
        2 * τ + 1 ≤ cutCap (pairCap G Y inf y2 y1) S)) :
    IsTau G τ ∧ (∀ K, IsVC G K → #K = τ → K = Y) ∧ ¬ Solvable G τ := by
  subst hcard
  have hlt := lt_inter_of_cuts G inf Y hcut
  obtain ⟨htau, huniq⟩ := isTau_unique_of_strict_hall G Y hvc fun T hT hne => by
    have := hlt T hT T hT hne hne
    rw [Finset.inter_self] at this
    omega
  refine ⟨htau, huniq, fun hsol => ?_⟩
  obtain ⟨Y1, h1, Y2, h2, hne1, hne2, hle⟩ :=
    (csorba_unique_independent_mvc_iff G _ Y htau hτ hvc rfl huniq hsafe).mp hsol
  exact absurd (hlt Y1 h1 Y2 h2 hne1 hne2) (not_lt.mpr hle)

/-- **Certificate soundness.** Let `Y` be an independent vertex cover of size `τ ≥ 1`. If every
unordered pair of members of `Y` comes with a valid flow of value at least `2τ + 1` in its pinned
network, then `G` is unsolvable at capacity `τ`; moreover `τ(G) = τ` and `Y` is the unique minimum
vertex cover, so neither has to be assumed. -/
theorem deadlock_certificate_sound (G : SimpleGraph V) [DecidableRel G.Adj] (τ inf : ℕ)
    (Y : Finset V) (hτ : 1 ≤ τ) (hvc : IsVC G Y) (hcard : #Y = τ) (hsafe : Safe G Y)
    (hcert : ∀ y1 ∈ Y, ∀ y2 ∈ Y, ∃ f val, 2 * τ + 1 ≤ val ∧
      (IsFlow (pairCap G Y inf y1 y2) .src .snk f val ∨
       IsFlow (pairCap G Y inf y2 y1) .src .snk f val)) :
    IsTau G τ ∧ (∀ K, IsVC G K → #K = τ → K = Y) ∧ ¬ Solvable G τ := by
  refine deadlock_of_cuts G τ inf Y hτ hvc hcard hsafe fun y1 hy1 y2 hy2 => ?_
  obtain ⟨f, val, hval, hf | hf⟩ := hcert y1 hy1 y2 hy2
  · exact Or.inl fun S hs ht => hval.trans (hf.le_cutCap hs ht)
  · exact Or.inr fun S hs ht => hval.trans (hf.le_cutCap hs ht)

/-- **The min-cut test is exact.** A bipartite graph is deadlocked at `τ = τ(G) ≥ 1` iff it has an
independent minimum vertex cover `Y` all of whose pinned networks have min cut at least `2τ + 1`
(`is_alcuin_deadlocked`, with max-flow = min-cut left to the flow solver). -/
theorem deadlock_iff_mincut (G : SimpleGraph V) [DecidableRel G.Adj] (τ inf : ℕ)
    (hbip : Bipartite G) (htau : IsTau G τ) (hτ : 1 ≤ τ) (hinf : 2 * τ + 1 ≤ inf) :
    ¬ Solvable G τ ↔ ∃ Y, IsVC G Y ∧ #Y = τ ∧ Safe G Y ∧ ∀ y1 ∈ Y, ∀ y2 ∈ Y,
      ∀ S : Finset (FlowNode V), .src ∈ S → .snk ∉ S →
        2 * τ + 1 ≤ cutCap (pairCap G Y inf y1 y2) S := by
  constructor
  · intro hns
    obtain ⟨Y, hvc, hcard⟩ := htau.1
    have hsafe : Safe G Y := by
      by_contra h
      exact hns (solvable_of_bipartite_not_safe_mvc G τ Y hbip hvc hcard h)
    have huniq : ∀ K, IsVC G K → #K = τ → K = Y := by
      intro K hK hKc
      by_contra h
      exact hns (solvable_of_two_mvcs G τ K Y hK hKc hvc hcard h)
    refine ⟨Y, hvc, hcard, hsafe, fun y1 hy1 y2 hy2 S hs ht => ?_⟩
    by_contra hlt
    obtain ⟨Y1, h1, Y2, h2, m1, m2, hle⟩ :=
      exists_pair_of_cut G Y inf hy1 hy2 S hs ht (by omega)
    refine hns ((csorba_unique_independent_mvc_iff G τ Y htau hτ hvc hcard huniq hsafe).mpr
      ⟨Y1, h1, Y2, h2, ⟨y1, m1⟩, ⟨y2, m2⟩, ?_⟩)
    change #(outNbr G Y Y1 ∩ outNbr G Y Y2) ≤ _
    omega
  · rintro ⟨Y, hvc, hcard, hsafe, hcut⟩
    exact (deadlock_of_cuts G τ inf Y hτ hvc hcard hsafe
      fun y1 h1 y2 h2 => Or.inl (hcut y1 h1 y2 h2)).2.2

/-! ## A core that need not cover the graph -/

/-- Deleting edges preserves solvability. -/
lemma solvable_mono_graph {G H : SimpleGraph V} (hle : H ≤ G) {C : ℕ} (h : Solvable G C) :
    Solvable H C := by
  obtain ⟨p, hp⟩ := h
  refine ⟨p, ?_⟩
  unfold Plan at hp ⊢
  generalize (State.init : State V) = s at hp ⊢
  induction p generalizing s with
  | nil => exact hp
  | cons S p ih =>
    exact ⟨⟨hp.1.1, hp.1.2.1, fun u hu v hv huv => hp.1.2.2 u hu v hv (hle huv)⟩, ih _ hp.2⟩

/-- Keep only the edges touching `Y`. -/
def coreGraph (G : SimpleGraph V) (Y : Finset V) : SimpleGraph V where
  Adj u v := G.Adj u v ∧ (u ∈ Y ∨ v ∈ Y)
  symm := ⟨fun _ _ h => ⟨h.1.symm, h.2.symm⟩⟩
  loopless := ⟨fun _ h => h.1.ne rfl⟩

instance (G : SimpleGraph V) [DecidableRel G.Adj] (Y : Finset V) :
    DecidableRel (coreGraph G Y).Adj := fun u v =>
  inferInstanceAs (Decidable (G.Adj u v ∧ (u ∈ Y ∨ v ∈ Y)))

/-- An independent core whose vertices all have degree `> τ = |Y|` forces the Csorba inequality,
with no assumption that `Y` covers `G`. -/
theorem csorba_core_necessary (G : SimpleGraph V) [DecidableRel G.Adj] (Y : Finset V)
    (hY1 : 1 ≤ Y.card) (hsafe : Safe G Y)
    (hdeg : ∀ y ∈ Y, Y.card < (univ.filter (G.Adj y)).card) (hsol : Solvable G Y.card) :
    ∃ Y1 ⊆ Y, ∃ Y2 ⊆ Y, Y1.Nonempty ∧ Y2.Nonempty ∧
      (univ.filter (fun x => (∃ y ∈ Y1, G.Adj y x) ∧ ∃ y ∈ Y2, G.Adj y x)).card
        ≤ Y1.card + Y2.card := by
  have hvc : IsVC (coreGraph G Y) Y := fun u v h => h.2
  have hsub : ∀ K, IsVC (coreGraph G Y) K → K.card ≤ Y.card → Y ⊆ K := by
    intro K hK hc y hy
    by_contra hyK
    have : univ.filter (G.Adj y) ⊆ K := fun x hx =>
      (hK y x ⟨(mem_filter.mp hx).2, Or.inl hy⟩).resolve_left hyK
    have := card_le_card this
    have := hdeg y hy
    omega
  have htau : IsTau (coreGraph G Y) Y.card :=
    ⟨⟨Y, hvc, rfl⟩, fun K hK => by
      by_contra hlt
      exact hlt (card_le_card (hsub K hK (by omega)))⟩
  obtain ⟨Y1, h1, Y2, h2, n1, n2, hle⟩ :=
    (csorba_unique_independent_mvc_iff (coreGraph G Y) Y.card Y htau hY1 hvc rfl
      (fun K hK hc => (eq_of_subset_of_card_le (hsub K hK hc.le) hc.le).symm)
      (fun u hu v hv h => hsafe u hu v hv h.1)).mp
      (solvable_mono_graph (H := coreGraph G Y) (fun _ _ (h : G.Adj _ _ ∧ _) => h.1) hsol)
  refine ⟨Y1, h1, Y2, h2, n1, n2, le_trans (card_le_card ?_) hle⟩
  rintro x hx
  obtain ⟨⟨a, ha, hax⟩, b, hb, hbx⟩ := (mem_filter.mp hx).2
  have hxY : x ∈ univ \ Y := mem_sdiff.mpr ⟨mem_univ x, fun h => hsafe a (h1 ha) x h hax⟩
  exact mem_inter.mpr ⟨mem_filter.mpr ⟨hxY, a, ha, hax, Or.inl (h1 ha)⟩,
    mem_filter.mpr ⟨hxY, b, hb, hbx, Or.inl (h2 hb)⟩⟩

/-! ## Two rules that fail -/

/-- Hubs `0,1,2` with hub edges `01, 12`; satellites `3` (all), `4,5` (`0,1`), `6,7` (`1,2`),
`8` (`0,2`). -/
def tier3DependentGraph : SimpleGraph (Fin 9) :=
  SimpleGraph.fromEdgeSet {s(0,1), s(1,2), s(0,3), s(1,3), s(2,3), s(0,4), s(1,4), s(0,5), s(1,5),
    s(1,6), s(2,6), s(1,7), s(2,7), s(0,8), s(2,8)}

instance : DecidableRel tier3DependentGraph.Adj := fun a b => by
  simp only [tier3DependentGraph, SimpleGraph.fromEdgeSet_adj, Set.mem_insert_iff,
    Set.mem_singleton_iff]
  infer_instance

/-- `tier3_soundness` needs core independence: here Tier 3 fires and capacity 3 suffices. -/
theorem tier3_needs_independent_core :
    Tier3Fires tier3DependentGraph 0 1 2 ∧ ¬ Safe tier3DependentGraph {0, 1, 2} ∧
      Solvable tier3DependentGraph 3 := by
  refine ⟨by unfold Tier3Fires pairScore; decide, by decide,
    [{0,1,2}, {1}, {1,4,5}, {0,1}, {1,3,8}, {1,2}, {1,6,7}, {1}, {0,1,2}], ?_⟩
  unfold Plan
  decide

/-- Hubs `0,1,2`; satellites `3,4,5,6` (all), `7` (`0,1`), `8` (`1,2`). -/
def naiveScoreGraph : SimpleGraph (Fin 9) :=
  SimpleGraph.fromEdgeSet {s(0,3), s(1,3), s(2,3), s(0,4), s(1,4), s(2,4), s(0,5), s(1,5), s(2,5),
    s(0,6), s(1,6), s(2,6), s(0,7), s(1,7), s(1,8), s(2,8)}

instance : DecidableRel naiveScoreGraph.Adj := fun a b => by
  simp only [naiveScoreGraph, SimpleGraph.fromEdgeSet_adj, Set.mem_insert_iff,
    Set.mem_singleton_iff]
  infer_instance

/-- Tier 1 needs a private matching. Counting core members that have a non-shared neighbour
scores `4 + 3 = 7 = 2τ + 1`, yet capacity 3 suffices, on a bipartite graph with `τ = 3`. -/
theorem naive_score_counterexample :
    let K : Finset (Fin 9) := {0, 1, 2}
    let shared := univ.filter (fun v => ∀ h ∈ K, naiveScoreGraph.Adj h v)
    shared.card + (K.filter (fun h => ∃ v, naiveScoreGraph.Adj h v ∧ v ∉ shared)).card = 7 ∧
      Bipartite naiveScoreGraph ∧ IsTau naiveScoreGraph 3 ∧
      IsVC naiveScoreGraph K ∧ Safe naiveScoreGraph K ∧ Solvable naiveScoreGraph 3 := by
  have hvc : IsVC naiveScoreGraph {0, 1, 2} := by unfold IsVC; decide
  refine ⟨by decide, ⟨{0, 1, 2}, by decide, by decide⟩, ⟨⟨{0, 1, 2}, hvc, by decide⟩, fun K hK => ?_⟩,
    hvc, by decide,
    [{0,1,2}, ∅, {3,4,5}, {0,1,2}, {6,7,8}, ∅, {0,1,2}], ?_⟩
  · -- the edges `03`, `14`, `25` form a matching, so every cover has at least three vertices
    have h03 := hK 0 3 (by decide)
    have h14 := hK 1 4 (by decide)
    have h25 := hK 2 5 (by decide)
    have key : ∀ a b c : Fin 9, a ∈ K → b ∈ K → c ∈ K → a ≠ b → a ≠ c → b ≠ c → 3 ≤ #K :=
      fun a b c ha hb hc hab hac hbc => Finset.two_lt_card.mpr ⟨a, ha, b, hb, c, hc, hab, hac, hbc⟩
    rcases h03 with a | a <;> rcases h14 with b | b <;> rcases h25 with c | c <;>
      exact key _ _ _ a b c (by decide) (by decide) (by decide)
  · unfold Plan
    decide

/-! ## The fifth Slack Ladder rung -/

/-- If `k = 5` is the lowest passing rung of the Slack Ladder, the fewest crossings is 9. -/
theorem lmin_nine_of_lowest_rung_five (G : SimpleGraph V) (C : ℕ)
    (hn : 1 ≤ Fintype.card V) (h5 : CanOrderedKCrossSlack G C 5)
    (hlow : ∀ j < 5, ¬ CanOrderedKCrossSlack G C j) : IsLmin G C 9 := by
  obtain ⟨p, hp, hlen⟩ := plan_of_canOrderedKCrossSlack G C 5 h5
  classical
  have hex : ∃ m, ∃ q, Plan G C q ∧ q.length = m := ⟨_, p, hp, rfl⟩
  obtain ⟨q, hq, hql⟩ := Nat.find_spec hex
  have hmin : ∀ r, Plan G C r → Nat.find hex ≤ r.length := fun r hr => Nat.find_min' hex ⟨r, hr, rfl⟩
  have hL : IsLmin G C (Nat.find hex) := ⟨⟨q, hq, hql⟩, hmin⟩
  have hle := hmin p hp
  have hodd := plan_length_odd G C q hq
  have hk : Nat.find hex = 9 := by
    by_contra hne
    have : ∃ k, 1 ≤ k ∧ k ≤ 4 ∧ Nat.find hex = 2 * k - 1 := by
      rw [hql] at hodd
      exact ⟨(Nat.find hex + 1) / 2, by omega, by omega, by omega⟩
    obtain ⟨k, h1, h4, he⟩ := this
    rw [he] at hL
    exact hlow k (by omega) ((slack_ladder_le_seven G C k hn h1 h4).1 hL).1
  exact hk ▸ hL

end PairExclusion
