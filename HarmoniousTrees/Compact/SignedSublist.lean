module

public import Mathlib.Algebra.BigOperators.Group.Finset.Sigma
public import Mathlib.Tactic

@[expose] public section

/-! Turn bounded integer coefficients into a sublist of distinct signed copies. -/

open Finset
open scoped BigOperators

namespace HarmoniousTrees.CompactDense

noncomputable section

variable {R : Type*} [Fintype R] [DecidableEq R]

def signedValue (b : Bool) (v : ℤ) : ℤ := if b then v else -v

/-- Each row is given exactly the prescribed number of copies in each sign.
All selected copies of a row have the sign of the row's coefficient. -/
theorem bounded_coefficients_have_signed_sublist (capacity : R → ℕ) (coefficient : R → ℤ)
    (hCap : ∀ r, (coefficient r).natAbs ≤ capacity r) :
    ∃ chosen : Finset (Σ r, Fin (capacity r) × Bool),
      (∀ token ∈ chosen, token.2.2 = decide (0 ≤ coefficient token.1)) ∧
      (∀ r, (chosen.filter (fun token => token.1=r)).card = (coefficient r).natAbs) ∧
      ∀ v : R → ℤ,
        (∑ token ∈ chosen, signedValue token.2.2 (v token.1)) = ∑ r, coefficient r * v r := by
  classical
  have hLarge (r : R) : (coefficient r).natAbs ≤ (univ : Finset (Fin (capacity r))).card := by
    simpa only [card_univ,Fintype.card_fin] using hCap r
  choose copies hSub hCount using fun r => exists_subset_card_eq (hLarge r)
  let chooseSign (r : R) (i : Fin (capacity r)) := (i,decide (0 ≤ coefficient r))
  let chosen := univ.sigma (fun r => (copies r).image (chooseSign r))
  have hSign (t : Σ r, Fin (capacity r) × Bool) (ht : t ∈ chosen) :
      t.2.2 = decide (0 ≤ coefficient t.1) := by
    obtain ⟨i,_,hi⟩ := mem_image.mp (mem_sigma.mp ht).2
    exact (congrArg Prod.snd hi).symm
  have hCopies (r : R) : (chosen.filter (fun token => token.1=r)).card =
      ((copies r).image (chooseSign r)).card := by
    let f : (Fin (capacity r) × Bool) ↪ (Σ r, Fin (capacity r) × Bool) :=
      ⟨fun t => ⟨r,t⟩,fun _ _ h => eq_of_heq (Sigma.mk.inj_iff.mp h).2⟩
    have hSet : chosen.filter (fun token => token.1=r) = ((copies r).image (chooseSign r)).map f := by
      ext ⟨s,t⟩
      by_cases he : s=r
      · subst s
        simp only [chosen,mem_filter,mem_sigma,mem_univ,true_and,and_true]
        constructor
        · intro ht
          exact mem_map.mpr ⟨t,ht,rfl⟩
        · rintro ht
          obtain ⟨u,hu,hEq⟩ := mem_map.mp ht
          exact f.injective hEq ▸ hu
      · exact iff_of_false (fun h => he (mem_filter.mp h).2)
          (fun h => he (congrArg Sigma.fst (mem_map.mp h).choose_spec.2).symm)
    rw [hSet,card_map]
  have hInj (r : R) : Function.Injective (chooseSign r) := fun _ _ h => congrArg Prod.fst h
  refine ⟨chosen,hSign,fun r => ?_,?_⟩
  · rw [hCopies,card_image_of_injective _ (hInj r),hCount]
  · intro v
    change (∑ token ∈ univ.sigma (fun r => (copies r).image (chooseSign r)), _) = _
    rw [sum_sigma]
    apply sum_congr rfl
    intro r _
    rw [sum_image (hInj r).injOn]
    change (∑ _i ∈ copies r, signedValue (decide (0 ≤ coefficient r)) (v r)) = _
    rw [sum_const,nsmul_eq_mul,hCount]
    by_cases h : 0 ≤ coefficient r
    · simp [signedValue,h,Int.natAbs_of_nonneg h]
    · have hn : 0 ≤ -coefficient r := by omega
      have hCast : ((coefficient r).natAbs : ℤ) = -coefficient r := by
        rw [← Int.natAbs_neg,Int.natAbs_of_nonneg hn]
      simp [signedValue,h,hCast]

end

end HarmoniousTrees.CompactDense
