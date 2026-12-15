module

public import HarmoniousTrees.Compact.StarVariance
public import Mathlib.Algebra.Order.Chebyshev

@[expose] public section

/-! The sum of star quota errors is bounded by the number of blocks and their local dependence. -/

open Finset
open scoped BigOperators Classical

namespace HarmoniousTrees.CompactDense

open DenseExact

noncomputable section

variable {Ω J G : Type*} [Fintype Ω] [DecidableEq J] [DecidableEq G]

theorem expected_star_quota_errors (μ : FiniteLaw Ω) (active : Finset J) (blocks : J → Finset G)
    (capacity : ℕ) (hCapacity : ∑ j ∈ active, (blocks j).card ≤ capacity)
    (quota : J → ℕ) (event : G → Ω → Prop) (near : G → Finset G) (D : ℕ)
    {p : ℝ} (hp : 0 ≤ p) (hp' : p ≤ 1)
    (hMean : ∀ x, μ.probability (event x)=p) (hNear : ∀ x, (near x).card ≤ D)
    (hInd : ∀ x y, y ∉ near x → μ.probability (fun ω => event x ω ∧ event y ω)=p*p)
    (hRound : ∀ j ∈ active, |((blocks j).card : ℝ)*p-quota j| ≤ 1) :
    μ.expect (fun ω => ∑ j ∈ active,
      |(((blocks j).filter (fun x => event x ω)).card : ℝ)-quota j|) ≤
      Real.sqrt ((D : ℝ)*active.card*capacity)+active.card := by
  let count (j : J) (ω : Ω) : ℝ := ((blocks j).filter (fun x => event x ω)).card
  let err (j : J) (ω : Ω) : ℝ := |count j ω-(quota j : ℝ)|
  let scale (j : J) := Real.sqrt ((D : ℝ)*(blocks j).card)
  have hCount (j : J) (ω : Ω) : count j ω=∑ x ∈ blocks j, eventValue (event x) ω := by
    dsimp only [count]
    rw [show (((blocks j).filter (fun x => event x ω)).card : ℝ) =
      ∑ _x ∈ (blocks j).filter (fun x => event x ω), (1 : ℝ) by simp, sum_filter]
    rfl
  have hLocal (j : J) (hj : j ∈ active) : μ.expect (err j) ≤ scale j+1 := by
    have hVariance := expected_local_count_error μ event (blocks j) near D hp hp'
      (fun x _ => hMean x)
      (fun x _ => (card_le_card inter_subset_right).trans (hNear x))
      (fun x _ y _ => hInd x y)
    have hDom (ω : Ω) : err j ω ≤ |count j ω-((blocks j).card : ℝ)*p|+1 := by
      dsimp only [err]
      calc
        _ = |(count j ω-((blocks j).card : ℝ)*p)+(((blocks j).card : ℝ)*p-quota j)| := by congr 1; ring
        _ ≤ _ := (abs_add_le _ _).trans (add_le_add le_rfl (hRound j hj))
    refine (expectation_le μ hDom).trans ?_
    rw [FiniteLaw.expect_add,FiniteLaw.expect_const]
    refine add_le_add ?_ le_rfl
    simpa only [scale,hCount] using hVariance
  have hSquare : (∑ j ∈ active, scale j)^2 ≤ (D : ℝ)*active.card*capacity := by
    have hCauchy := (active.val.map scale).sq_sum_le_card_mul_sum_sq
    have hCS : (∑ j ∈ active, scale j)^2 ≤ (active.card : ℝ)*∑ j ∈ active, (scale j)^2 := by
      simpa only [Finset.sum,Multiset.map_map,Function.comp_def,Multiset.card_map,Finset.card] using hCauchy
    have hSq (j : J) : (scale j)^2 = (D : ℝ)*(blocks j).card := Real.sq_sqrt (by positivity)
    simp_rw [hSq,← mul_sum] at hCS
    have hC : (∑ j ∈ active, ((blocks j).card : ℝ)) ≤ (capacity : ℝ) := by exact_mod_cast hCapacity
    refine hCS.trans ?_
    calc
      _ = ((D : ℝ)*active.card)*(∑ j ∈ active, ((blocks j).card : ℝ)) := by ring
      _ ≤ _ := mul_le_mul_of_nonneg_left hC (by positivity)
  have hScale : (∑ j ∈ active, scale j) ≤ Real.sqrt ((D : ℝ)*active.card*capacity) := by
    have hs := Real.sq_sqrt (show 0 ≤ (D : ℝ)*active.card*capacity by positivity)
    have hNonneg : 0 ≤ ∑ j ∈ active, scale j := sum_nonneg (fun _ _ => Real.sqrt_nonneg _)
    nlinarith [Real.sqrt_nonneg ((D : ℝ)*active.card*capacity)]
  change μ.expect (fun ω => ∑ j ∈ active, err j ω) ≤ _
  rw [expectation_sum]
  refine (sum_le_sum hLocal).trans ?_
  rw [sum_add_distrib]
  rw [sum_const,nsmul_eq_mul,mul_one]
  exact add_le_add hScale le_rfl

end

end HarmoniousTrees.CompactDense
