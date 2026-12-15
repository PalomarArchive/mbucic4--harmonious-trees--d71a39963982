module

public import HarmoniousTrees.Compact.ExactWeightStability
public import HarmoniousTrees.WeightedGreedyIteration

@[expose] public section

/-! A near-perfect zero-sum matching after the appendix's weight adjustment. -/

open Finset
open scoped BigOperators ZMod

namespace HarmoniousTrees.CompactDense

open HallPaige WeightedGreedy

variable {n : ℕ} [NeZero n]

noncomputable section

def cyclicWeightedState (A : CyclicParts n) (w : CyclicEdge n → ℝ)
    (hNonnegative : ∀ e ∈ zeroSumEdges A, 0 ≤ w e) : State (ZMod n) where
  parts := A
  weight e := if e ∈ zeroSumEdges A then w e else 0
  weight_nonneg e := by
    split_ifs with he
    · exact hNonnegative e he
    · exact le_rfl
  support e he := by
    split_ifs at he with h
    · exact (mem_filter.1 h).2.2
    · exact (lt_irrefl 0 he).elim

private theorem cyclicWeightedState_sum (A : CyclicParts n) (w : CyclicEdge n → ℝ)
    (hNonnegative : ∀ e ∈ zeroSumEdges A, 0 ≤ w e) (P : CyclicEdge n → Prop) [DecidablePred P] :
    (∑ e, if P e then (cyclicWeightedState A w hNonnegative).weight e else 0) =
      ∑ e ∈ (zeroSumEdges A).filter P, w e := by
  let Z := zeroSumEdges A
  have hZ : (univ : Finset (CyclicEdge n)).filter (· ∈ Z) = Z := by ext; simp
  rw [sum_filter]
  change _ = ∑ e ∈ Z, if P e then w e else 0
  rw [← hZ, sum_filter]
  apply sum_congr rfl
  intro e _
  change (if P e then (if e ∈ Z then w e else 0) else 0) = _
  by_cases he : e ∈ Z <;> by_cases hp : P e <;> simp [he,hp]

theorem cyclicWeightedState_degree (A : CyclicParts n) (w : CyclicEdge n → ℝ)
    (hNonnegative : ∀ e ∈ zeroSumEdges A, 0 ≤ w e) (i : Fin 3) (x : ZMod n) :
    (cyclicWeightedState A w hNonnegative).degree (i,x) = exactWeightedDegree A w i x :=
  cyclicWeightedState_sum A w hNonnegative _

theorem cyclicWeightedState_error (A : CyclicParts n) (w : CyclicEdge n → ℝ)
    (hNonnegative : ∀ e ∈ zeroSumEdges A, 0 ≤ w e) (d : ℝ) :
    (cyclicWeightedState A w hNonnegative).error d = adjustmentEnergy A w d := by
  unfold State.error State.vertices adjustmentEnergy partErrorEnergy
  rw [sum_filter, Fintype.sum_prod_type]
  apply sum_congr rfl
  intro i _
  rw [← sum_filter]
  have hF : (univ : Finset (ZMod n)).filter (fun x => x ∈ (cyclicWeightedState A w hNonnegative).parts i) = A i := by
    ext x
    change x ∈ (univ : Finset (ZMod n)).filter (fun x => x ∈ A i) ↔ x ∈ A i
    simp only [mem_filter, mem_univ, true_and]
  rw [hF]
  exact sum_congr rfl (fun x hx => by rw [cyclicWeightedState_degree, exactError, ite_eq_left hx])

theorem cyclicWeightedState_codegree_le_two (A : CyclicParts n) (w : CyclicEdge n → ℝ)
    (hNonnegative : ∀ e ∈ zeroSumEdges A, 0 ≤ w e) (hUpper : ∀ e ∈ zeroSumEdges A, w e ≤ 2)
    (x y : Vertex (ZMod n)) (hxy : x.1 ≠ y.1) : (cyclicWeightedState A w hNonnegative).codegree x y ≤ 2 := by
  let P (e : CyclicEdge n) := e x.1 = x.2 ∧ e y.1 = y.2
  let E := (zeroSumEdges A).filter P
  have hCard : E.card ≤ 1 := by
    apply card_le_one.2
    intro e he f hf
    obtain ⟨heEdge,he₁,he₂⟩ := mem_filter.1 he
    obtain ⟨hfEdge,hf₁,hf₂⟩ := mem_filter.1 hf
    exact zeroSum_linear (mem_filter.1 heEdge).2.1 (mem_filter.1 hfEdge).2.1 hxy
      (he₁.trans hf₁.symm) (he₂.trans hf₂.symm)
  change (∑ e, if P e then (cyclicWeightedState A w hNonnegative).weight e else 0) ≤ 2
  rw [cyclicWeightedState_sum A w hNonnegative P]
  calc
    _ ≤ ∑ _e ∈ E, (2 : ℝ) := sum_le_sum (fun _ he => hUpper _ (mem_filter.1 he).1)
    _ = (E.card : ℝ)*2 := by simp
    _ ≤ _ := by norm_cast; omega

theorem adjusted_near_perfect_matching (A : CyclicParts n) {s cutoff : ℕ}
    (hCut : 0 < cutoff) (hCS : cutoff ≤ s) (hCard : ∀ i, (A i).card = s) {B : ℝ}
    (hB : 0 ≤ B) (hBd : B ≤ targetDegree n s)
    (hDegree : ∀ i x, x ∈ A i → |(zeroSumDegree A i x : ℝ)-targetDegree n s| ≤ B)
    (hFour : ∀ i a, a ≠ 0 → ‖𝓕 (fun x => (indicator (A i) x : ℂ)) a‖ ≤ B)
    (rounds : ℕ) (hSmall : (11 : ℝ)^rounds*B/targetDegree n s ≤ 1/2)
    (hEnergy : (9*(B/targetDegree n s)^2)^rounds*(3*(s : ℝ)*B^2) ≤ 1)
    (hCutoff : ((s : ℝ)/(cutoff : ℝ))^13*(1/((s : ℝ)*(targetDegree n s)^2)+200/targetDegree n s) ≤ 1/2) :
    ∃ M : Finset (CyclicEdge n), Matching M ∧ (∀ i, covered M i ⊆ A i) ∧
      ∀ i, (A i \ covered M i).card = cutoff := by
  let d := targetDegree n s
  let w := adjustWeights A s d rounds
  have hs : 0 < s := hCut.trans_le hCS
  have hsR : 0 < (s : ℝ) := by exact_mod_cast hs
  have hnR : 0 < (n : ℝ) := by exact_mod_cast Nat.pos_of_ne_zero (NeZero.ne n)
  have hd : 0 < d := by dsimp [d,targetDegree]; positivity
  have hSN : s ≤ n := by
    have h := card_le_card (subset_univ (A 0))
    rw [hCard, card_univ, ZMod.card] at h
    exact h
  have hNear (e : CyclicEdge n) (he : e ∈ zeroSumEdges A) : |w e - 1| ≤ 1/2 :=
    ((adjustWeights_stability A hs hCard hd hB hBd hDegree rounds).2 e he).trans hSmall
  have hLower : ∀ e ∈ zeroSumEdges A, 0 ≤ w e := fun e he => by linarith [(abs_le.1 (hNear e he)).1]
  have hUpper : ∀ e ∈ zeroSumEdges A, w e ≤ 2 := fun e he => by linarith [(abs_le.1 (hNear e he)).2]
  let S := cyclicWeightedState A w hLower
  have hS : S.error d ≤ 1 := by
    rw [cyclicWeightedState_error]
    exact (adjustWeights_energy A hs hCard hDegree hFour rounds).trans hEnergy
  have hInit : ((s : ℝ)/(cutoff : ℝ))^13*(S.error d/((s : ℝ)*d^2)+100*2/d) ≤ 1/2 :=
    (mul_le_mul_of_nonneg_left (add_le_add (div_le_div_of_nonneg_right hS (by positivity)) le_rfl)
      (by positivity)).trans (by simpa only [show (100 : ℝ)*2 = 200 by norm_num] using hCutoff)
  obtain ⟨M, hM, hCM⟩ := S.greedy_to_cutoff_normalized hCut hCS hSN hCard (by norm_num : (1 : ℝ) ≤ 2)
    (cyclicWeightedState_codegree_le_two A w hLower hUpper) hInit
  have hEdge (e : CyclicEdge n) (he : e ∈ M) : e ∈ zeroSumEdges A := by
    have h := hM.positive e he
    change 0 < (if e ∈ zeroSumEdges A then w e else 0) at h
    split_ifs at h with hZ
    · exact hZ
    · exact (lt_irrefl 0 h).elim
  have hMatch : Matching M := ⟨fun e he => (mem_filter.1 (hEdge e he)).2.1, hM.distinct⟩
  have hSubset (i : Fin 3) : covered M i ⊆ A i := by
    intro x hx
    obtain ⟨e,he,rfl⟩ := mem_image.1 hx
    exact (mem_filter.1 (hEdge e he)).2.2 i
  refine ⟨M, hMatch, hSubset, fun i => ?_⟩
  have hcard := card_sdiff_add_card_eq_card (hSubset i)
  rw [hMatch.card_covered i, hCard i, hCM] at hcard
  omega

end

end HarmoniousTrees.CompactDense
