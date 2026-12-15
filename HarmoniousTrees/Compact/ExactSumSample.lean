module

public import HarmoniousTrees.Compact.RobustLeafSample
public import HarmoniousTrees.DenseMatching

@[expose] public section

/-! Read a zero-sum robust sample using the equation `x+y=z`. -/

open Finset
open scoped BigOperators symmDiff

namespace HarmoniousTrees.CompactDense

open DenseExact HallPaige

variable {n : ℕ} [NeZero n]

theorem sum_matching_of_robust_sample {raw A : CyclicParts n} {b : ℝ}
    (hExact : DenseExactSampleGood (flipThird raw) b)
    (hCard : ∀ i, (A i).card=(A 0).card)
    (hSum : (∑ x ∈ A 0,x)+(∑ y ∈ A 1,y)=∑ z ∈ A 2,z)
    (hZero₀ : 0 ∉ A 0) (hZero₁ : 0 ∉ A 1)
    (hNear : ∀ i, ((raw i ∆ A i).card : ℝ) ≤ (n : ℝ)^(1-50*b)) :
    PerfectSumMatching A := by
  apply (sum_matching_flip A).mp
  refine hExact (flipThird A) ?_ hZero₀ hZero₁ ?_
  · refine ⟨?_,?_⟩
    · intro i
      fin_cases i <;> simp only [flipThird,Fin.reduceFinMk,Fin.isValue,reduceCtorEq,ite_false,ite_true,card_negateSet] <;>
        first | rfl | exact hCard _
    · rw [Fin.sum_univ_three]
      change (∑ x ∈ A 0,x)+(∑ y ∈ A 1,y)+∑ z ∈ negateSet (A 2),z=0
      rw [show (∑ z ∈ negateSet (A 2), z) = -(∑ z ∈ A 2,z) by
        unfold negateSet
        rw [sum_image (fun _ _ _ _ h => neg_injective h),sum_neg_distrib],hSum,add_neg_cancel]
  · intro i
    fin_cases i
    · exact hNear 0
    · exact hNear 1
    · change ((negateSet (raw 2) ∆ negateSet (A 2)).card : ℝ) ≤ _
      have hSet : negateSet (raw 2) ∆ negateSet (A 2) = negateSet (raw 2 ∆ A 2) := by
        ext x
        simp only [mem_negateSet,mem_symmDiff]
      rw [hSet,card_negateSet]
      exact hNear 2

end HarmoniousTrees.CompactDense
