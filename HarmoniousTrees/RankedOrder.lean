module

public import HarmoniousTrees.Main
public import Mathlib.Algebra.BigOperators.Group.Finset.Piecewise
public import Mathlib.Order.Interval.Finset.Nat

@[expose] public section

/-! A ranked elimination order for a sparse multigraph. Edges have their
own type, so parallel edges contribute individually to each degree. -/

namespace HarmoniousTrees.RankedOrder

open scoped BigOperators

variable {W E : Type*} [DecidableEq W] [Fintype E]

def internalEdges (left right : E → W) (s : Finset W) : Finset E :=
  Finset.univ.filter (fun e => left e ∈ s ∧ right e ∈ s)

def degree (left right : E → W) (s : Finset W) (w : W) : ℕ :=
  ((internalEdges left right s).filter (fun e => left e = w ∨ right e = w)).card

private theorem degree_sum (left right : E → W) (hNoLoop : ∀ e, left e ≠ right e) (s : Finset W) :
    ∑ w ∈ s, degree left right s w = 2 * (internalEdges left right s).card := by
  classical
  let edges := internalEdges left right s
  have hDeg (w : W) : degree left right s w =
      ∑ e ∈ edges, ((if left e = w then 1 else 0) + if right e = w then 1 else 0) := by
    change (edges.filter (fun e => left e = w ∨ right e = w)).card = _
    rw [Finset.card_eq_sum_ones, Finset.sum_filter]
    apply Finset.sum_congr rfl
    intro e he
    by_cases hl : left e = w <;> by_cases hr : right e = w
    · exact (hNoLoop e (hl.trans hr.symm)).elim
    · simp [hl, hr]
    · simp [hl, hr]
    · simp [hl, hr]
  simp_rw [hDeg]
  rw [Finset.sum_comm]
  have hEach (e : E) (he : e ∈ edges) :
      (∑ w ∈ s, ((if left e = w then 1 else 0) + if right e = w then 1 else 0)) = 2 := by
    have hp : left e ∈ s ∧ right e ∈ s := (Finset.mem_filter.mp he).2
    rw [Finset.sum_add_distrib, Finset.sum_ite_eq, Finset.sum_ite_eq]
    simp [hp.1, hp.2]
  rw [Finset.sum_congr rfl hEach]
  simp [edges, mul_comm]

private theorem eligible_majority (left right : E → W) (hNoLoop : ∀ e, left e ≠ right e)
    (s : Finset W) (hDense : (internalEdges left right s).card < 2 * s.card) :
    s.card < 2 * (s.filter (fun w => degree left right s w ≤ 8)).card := by
  classical
  let ineligible := s.filter (fun w => ¬ degree left right s w ≤ 8)
  have hSub : ineligible ⊆ s := Finset.filter_subset _ _
  have hDegSum := degree_sum left right hNoLoop s
  have hIneligible : 9 * ineligible.card ≤ ∑ w ∈ s, degree left right s w := by
    calc
      _ = ∑ _w ∈ ineligible, 9 := by simp [mul_comm]
      _ ≤ ∑ w ∈ ineligible, degree left right s w := by
        apply Finset.sum_le_sum
        intro w hw
        exact Nat.lt_of_not_ge (Finset.mem_filter.mp hw).2
      _ ≤ _ := Finset.sum_le_sum_of_subset_of_nonneg hSub (fun _ _ _ => Nat.zero_le _)
  have hCount := Finset.card_filter_add_card_filter_not (s := s)
    (fun w => degree left right s w ≤ 8)
  change (s.filter (fun w => degree left right s w ≤ 8)).card + ineligible.card = s.card at hCount
  omega

private theorem eligible_with_small_position (left right : E → W) (hNoLoop : ∀ e, left e ≠ right e)
    (rank : W → ℕ) (hRankInj : Function.Injective rank) (hRankPos : ∀ w, 0 < rank w)
    (s : Finset W) (hDense : (internalEdges left right s).card < 2 * s.card) :
    ∃ w ∈ s, degree left right s w ≤ 8 ∧ s.card ≤ 2 * rank w := by
  classical
  let eligible := s.filter (fun w => degree left right s w ≤ 8)
  have hMany : s.card < 2 * eligible.card := eligible_majority left right hNoLoop s hDense
  have hEligible : eligible.Nonempty := Finset.card_pos.mp (by omega)
  obtain ⟨w, hw, hMax⟩ := Finset.exists_max_image eligible rank hEligible
  have hR : eligible.image rank ⊆ Finset.Icc 1 (rank w) := by
    intro k hk
    obtain ⟨a, ha, rfl⟩ := Finset.mem_image.mp hk
    exact Finset.mem_Icc.mpr ⟨hRankPos a, hMax a ha⟩
  have hCard := Finset.card_le_card hR
  rw [Finset.card_image_of_injective _ hRankInj, Nat.card_Icc] at hCard
  exact ⟨w, (Finset.mem_filter.mp hw).1, (Finset.mem_filter.mp hw).2, by omega⟩

/-- A sparse multigraph admits an order in which a group of rank `i`
occurs by position `2*i` and has at most eight edges to earlier groups.
The prefix includes the group being counted. The no-loop hypothesis makes
every edge counted there lead to an earlier group. -/
theorem exists_ranked_order (left right : E → W) (hNoLoop : ∀ e, left e ≠ right e)
    (rank : W → ℕ) (hRankInj : Function.Injective rank) (hRankPos : ∀ w, 0 < rank w)
    (dense : ∀ s : Finset W, s.Nonempty → (internalEdges left right s).card < 2 * s.card)
    (s : Finset W) :
    ∃ order : List W, order.Nodup ∧ (∀ w, w ∈ order ↔ w ∈ s) ∧
      ∀ w ∈ order, order.idxOf w + 1 ≤ 2 * rank w ∧
        degree left right ((order.take (order.idxOf w + 1)).toFinset) w ≤ 8 := by
  classical
  induction s using Finset.strongInduction with
  | H s ih =>
    by_cases hs : s.Nonempty
    · obtain ⟨v, hv, hDeg, hPos⟩ := eligible_with_small_position left right hNoLoop rank
        hRankInj hRankPos s (dense s hs)
      obtain ⟨prior, hPriorNodup, hPriorMem, hPrior⟩ := ih (s.erase v) (Finset.erase_ssubset hv)
      have hvNot : v ∉ prior := by simp [hPriorMem]
      have hMem (w : W) : w ∈ prior ++ [v] ↔ w ∈ s := by
        simp only [List.mem_append, List.mem_singleton, hPriorMem, Finset.mem_erase]
        constructor
        · rintro (h | rfl)
          · exact h.2
          · exact hv
        · intro hw
          by_cases he : w = v
          · exact Or.inr he
          · exact Or.inl ⟨he, hw⟩
      have hSites : (prior ++ [v]).toFinset = s :=
        Finset.ext (fun w => (List.mem_toFinset).trans (hMem w))
      have hLength : prior.length + 1 = s.card := by
        have hPriorSites : prior.toFinset = s.erase v :=
          Finset.ext (fun w => List.mem_toFinset.trans (hPriorMem w))
        rw [← List.toFinset_card_of_nodup hPriorNodup, hPriorSites]
        exact Finset.card_erase_add_one hv
      refine ⟨prior ++ [v], List.nodup_append.mpr ⟨hPriorNodup, by simp, ?_⟩, hMem, ?_⟩
      · intro u hu w hw
        have he : w = v := List.mem_singleton.mp hw
        subst w
        exact fun he => hvNot (he ▸ hu)
      · intro w hw
        rcases List.mem_append.mp hw with hBefore | hLast
        · have hIdx : prior.idxOf w + 1 ≤ prior.length := List.idxOf_lt_length_of_mem hBefore
          rw [List.idxOf_append_of_mem hBefore, List.take_append_of_le_length hIdx]
          exact hPrior w hBefore
        · have he : w = v := List.mem_singleton.mp hLast
          subst w
          have hIdx : (prior ++ [v]).idxOf v = prior.length := by
            simp [List.idxOf_append_of_notMem hvNot]
          rw [hIdx, List.take_of_length_le (by simp), hSites, hLength]
          exact ⟨hPos, hDeg⟩
    · have he : s = ∅ := Finset.not_nonempty_iff_eq_empty.mp hs
      subst s
      exact ⟨[], by simp, by simp, by simp⟩

end HarmoniousTrees.RankedOrder
