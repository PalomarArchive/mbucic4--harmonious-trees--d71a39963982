module

public import HarmoniousTrees.Compact.LeafStatistics
public import HarmoniousTrees.HallPaigeFanProbability

@[expose] public section

/-! Simultaneously select a leaf-model sample with the exact matching statistics. -/

open Finset
open scoped BigOperators ZMod

namespace HarmoniousTrees.CompactDense

open DenseExact WeightedGreedy

noncomputable section

variable {n : ℕ} [NeZero n]

def LeafStatisticsGood (p d : ℝ) (draw : ZMod n → Fin 3) : Prop :=
    let raw := leafZeroSumModel draw
    (∀ i, |((raw i).card : ℝ)-n*p| < d) ∧
    (∀ i k, k ≠ 0 → ‖𝓕 (fun x => (indicator (raw i) x : ℂ)) k‖ < 2*d) ∧
    (∀ i j k : Fin 3, i ≠ j → i ≠ k → j ≠ k → ∀ a : ZMod n, (a ≠ 0 ∨ i=2) →
      |((pairsFor raw j k a).card : ℝ)-n*p^2| < d+2)

theorem exists_leaf_raw_statistics_and {p t d : ℝ} (hp : 0 ≤ p) (hp' : p ≤ 1/4)
    (ht : 0 ≤ t) (ht' : t*2 ≤ 1)
    (extra : (ZMod n → Fin 3) → Prop)
    (hFew : (3+30*(n : ℝ))*(4*Real.exp (-(t*d)+(n : ℝ)*(t*2)^2)) +
      (FiniteLaw.product (fun _ : ZMod n => exteriorLaw p hp hp')).probability (fun x => ¬extra x) < 1) :
    ∃ draw : ZMod n → Fin 3, LeafStatisticsGood p d draw ∧ extra draw := by
  classical
  let law := FiniteLaw.product (fun _ : ZMod n => exteriorLaw p hp hp')
  let Fail := Fin 3 ⊕ ((Fin 3 × ZMod n) ⊕ (Fin 3 × Fin 3 × Fin 3 × ZMod n))
  let bad (u : Fail) (x : ZMod n → Fin 3) : Prop :=
    match u with
    | .inl i => d ≤ |((leafZeroSumModel x i).card : ℝ)-n*p|
    | .inr (.inl (i,k)) => k ≠ 0 ∧ 2*d ≤ ‖𝓕 (fun z => (indicator (leafZeroSumModel x i) z : ℂ)) k‖
    | .inr (.inr (i,j,k,a)) => i ≠ j ∧ i ≠ k ∧ j ≠ k ∧ (a ≠ 0 ∨ i=2) ∧
        d+2 ≤ |((pairsFor (leafZeroSumModel x) j k a).card : ℝ)-n*p^2|
  let F := 4*Real.exp (-(t*d)+(n : ℝ)*(t*2)^2)
  have hScale : Real.exp (-(t*d)+(n : ℝ)*t^2) ≤ Real.exp (-(t*d)+(n : ℝ)*(t*2)^2) := by
    apply Real.exp_le_exp.mpr
    have htSquare : t^2 ≤ (t*2)^2 := pow_le_pow_left₀ ht (by linarith) 2
    exact add_le_add le_rfl (mul_le_mul_of_nonneg_left htSquare (by positivity))
  have hF₀ : 0 ≤ F := by dsimp only [F]; positivity
  have hOne (u : Fail) : law.probability (bad u) ≤ F := by
    rcases u with i | ⟨i,k⟩ | ⟨i,j,k,a⟩
    · have htOne : t ≤ 1 := by linarith
      change law.probability _ ≤ _
      exact (leaf_card_and_fourier_tails hp hp' i ht htOne d).1.trans
        (by dsimp only [F]; linarith [Real.exp_nonneg (-(t*d)+(n : ℝ)*t^2)])
    · by_cases hk : k=0
      · simp [bad,hk,FiniteLaw.probability,hF₀]
      · have htOne : t ≤ 1 := by linarith
        have hTail := (leaf_card_and_fourier_tails hp hp' i ht htOne d).2 k hk
        exact (FiniteLaw.probability_mono law (fun x hx => hx.2)).trans
          (hTail.trans (mul_le_mul_of_nonneg_left hScale (by norm_num)))
    · by_cases h : i ≠ j ∧ i ≠ k ∧ j ≠ k ∧ (a ≠ 0 ∨ i=2)
      · obtain ⟨hij,hik,hjk,ha⟩ := h
        have hTail := leaf_pairs_tail hp hp' hij hik hjk a ha ht ht' d
        exact (FiniteLaw.probability_mono law (fun x hx => hx.2.2.2.2)).trans
          (hTail.trans (by dsimp only [F]; linarith [Real.exp_nonneg (-(t*d)+(n : ℝ)*(t*2)^2)]))
      · have hNo (x : ZMod n → Fin 3) : ¬bad (.inr (.inr (i,j,k,a))) x :=
          fun hx => h ⟨hx.1,hx.2.1,hx.2.2.1,hx.2.2.2.1⟩
        simp [FiniteLaw.probability,hNo,hF₀]
  have hProb : law.probability (fun x => ∃ u, bad u x) ≤
      (3+30*(n : ℝ))*(4*Real.exp (-(t*d)+(n : ℝ)*(t*2)^2)) := by
    refine (law.probability_exists_le_sum bad).trans ?_
    apply (sum_le_sum (fun i (_ : i ∈ univ) => hOne i)).trans_eq
    have hCard : (Fintype.card Fail : ℝ) = 3+30*(n : ℝ) := by
      simp only [Fail,Fintype.card_sum,Fintype.card_prod,Fintype.card_fin,ZMod.card,Nat.cast_add,
        Nat.cast_mul,Nat.cast_ofNat]
      ring
    simp only [sum_const,nsmul_eq_mul,card_univ,hCard,F]
  obtain ⟨draw,hNoBad,hExtra⟩ := law.exists_outside_two_events (fun x => ∃ u, bad u x)
    (fun x => ¬extra x) ((add_le_add hProb le_rfl).trans_lt hFew)
  have hDraw (i : Fail) : ¬bad i draw := fun h => hNoBad ⟨i,h⟩
  refine ⟨draw,?_,not_not.mp hExtra⟩
  exact ⟨fun i => not_le.mp (hDraw (.inl i)),
    fun i k hk => not_le.mp (fun h => hDraw (.inr (.inl (i,k))) ⟨hk,h⟩),
    fun i j k hij hik hjk a ha => not_le.mp (fun h => hDraw (.inr (.inr (i,j,k,a))) ⟨hij,hik,hjk,ha,h⟩)⟩

theorem exists_leaf_raw_statistics {p t d : ℝ} (hp : 0 ≤ p) (hp' : p ≤ 1/4)
    (ht : 0 ≤ t) (ht' : t*2 ≤ 1)
    (hFew : (3+30*(n : ℝ))*(4*Real.exp (-(t*d)+(n : ℝ)*(t*2)^2)) < 1) :
    ∃ draw : ZMod n → Fin 3, LeafStatisticsGood p d draw := by
  obtain ⟨draw,h⟩ := exists_leaf_raw_statistics_and hp hp' ht ht' (fun _ => True)
    (by simpa [FiniteLaw.probability] using hFew)
  exact ⟨draw,h.1⟩

end

end HarmoniousTrees.CompactDense
