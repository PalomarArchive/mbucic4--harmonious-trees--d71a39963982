module

public import HarmoniousTrees.Compact.DenseStarLayout
public import HarmoniousTrees.Compact.DenseStagePlan

@[expose] public section

/-! Bound both the total number of star sites and the shortfall after trimming each block. -/

open Finset
open scoped BigOperators Classical ZMod

namespace HarmoniousTrees.CompactDense

noncomputable section

variable {n : ℕ} [NeZero n] {I : Type*} [Fintype I] [DecidableEq I]
    {q : I → ℕ} {shift : I → ZMod n} {U : ℕ}

theorem positions_total {A : Type*} [DecidableEq A] (R : Finset A) (f : A → I) :
    ∑ i, (positionsFor R f i).card = R.card := by
  simpa [positionsFor] using sum_card_fiberwise_eq_card_filter R univ f

namespace StarLayout

variable (P : StarLayout q shift U)

def blocks (i : I) := positionsFor univ P.owner i

theorem total : (∑ i, (P.blocks i).card) = n :=
  (positions_total univ P.owner).trans (by rw [card_univ,ZMod.card])

theorem count (R : Finset (ZMod n)) {b : ℝ}
    (h : starQuotaError univ P.blocks q R < (n:ℝ)^(1-100*b)) :
    R.card ≤ (∑ i, q i) + denseSlack n b ∧
    (∑ i, (q i - (positionsFor R P.owner i).card)) ≤ denseSlack n b := by
  let f (i : I) := (positionsFor R P.owner i).card
  have hp (i : I) : (P.blocks i ∩ R).card = f i := by
    unfold f blocks
    congr 1
    ext x
    simp [positionsFor,and_comm]
  unfold starQuotaError at h
  simp_rw [hp] at h
  have hE : (∑ i, |(f i:ℝ)-q i|) ≤ (denseSlack n b:ℝ) := h.le.trans (Nat.le_ceil _)
  constructor
  · have hS : (∑ i, (f i:ℝ)) - (∑ i, (q i:ℝ)) ≤ (denseSlack n b:ℝ) := by
      rw [← sum_sub_distrib]
      exact (sum_le_sum (fun i _ => le_abs_self _)).trans hE
    rw [← positions_total R P.owner]
    exact_mod_cast sub_le_iff_le_add'.mp hS
  · have hS : (∑ i, ((q i - f i : ℕ):ℝ)) ≤ (denseSlack n b:ℝ) := by
      refine le_trans ?_ hE
      apply sum_le_sum
      intro i _
      rcases le_total (f i) (q i) with hi|hi
      · rw [Nat.cast_sub hi,abs_sub_comm]
        exact le_abs_self _
      · rw [Nat.sub_eq_zero_of_le hi,Nat.cast_zero]
        exact abs_nonneg _
    exact_mod_cast hS

theorem trim (R forbidden : Finset (ZMod n)) {b : ℝ}
    (h : starQuotaError univ P.blocks q R < (n:ℝ)^(1-100*b)) :
    ∃ part : I → Finset (ZMod n),
      (∀ i, (part i).card ≤ q i) ∧
      (∀ i x, x ∈ part i → x ∈ R ∧ x ∉ forbidden ∧ P.π x = x+shift i) ∧
      (∀ i j, i ≠ j → Disjoint (part i) (part j)) ∧
      (∑ i, q i) ≤ (∑ i, (part i).card) + denseSlack n b + U + forbidden.card := by
  obtain ⟨part,hP,hDis,hCost⟩ := allocate_retained_star_positions R (P.bad ∪ forbidden) P.owner q
  refine ⟨part,fun i => (hP i).2,?_,hDis,?_⟩
  · intro i x hx
    obtain ⟨hR,hi⟩ := mem_filter.mp ((hP i).1 hx)
    obtain ⟨hr,hn⟩ := mem_sdiff.mp hR
    refine ⟨hr,fun h => hn (mem_union_right _ h),?_⟩
    rw [P.move x (fun h => hn (mem_union_left _ h)),hi]
  · have he : (∑ i, (q i - (part i).card)) + (∑ i, (part i).card) = ∑ i, q i := by
      rw [← sum_add_distrib]
      exact sum_congr rfl (fun i _ => Nat.sub_add_cancel (hP i).2)
    have hc := hCost.trans (Nat.add_le_add (P.count R h).2
      ((card_union_le _ _).trans (Nat.add_le_add_right P.small _)))
    omega

end StarLayout

end

end HarmoniousTrees.CompactDense
