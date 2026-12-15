module

public import HarmoniousTrees.Compact.DensePathBalance
public import Mathlib.Order.SymmDiff

@[expose] public section

/-! Keep every available sampled colour pair and bound the unpaired colours. -/

open Finset
open scoped BigOperators Classical symmDiff

namespace HarmoniousTrees.CompactDense

noncomputable section

variable {A : Type*} [AddCommGroup A] [DecidableEq A]

def pathColourPairSet (S : Finset A) (step : A) : Finset A :=
  (S ×ˢ (univ : Finset Bool)).image (fun x => x.1+(if x.2 then step else 0))

def availablePathStarts (S colours : Finset A) (step : A) : Finset A :=
  S.filter fun x => x ∈ colours ∧ x+step ∈ colours

theorem path_colour_pair_set_card (S : Finset A) (step : A)
    (hInj : Set.InjOn (fun x : A × Bool => x.1+(if x.2 then step else 0))
      (↑(S ×ˢ (univ : Finset Bool) : Finset (A × Bool)) : Set (A × Bool))) :
    (pathColourPairSet S step).card=2*S.card ∧
      (∑ z ∈ pathColourPairSet S step,z)=2 • (∑ x ∈ S,x)+S.card • step := by
  constructor
  · rw [pathColourPairSet,card_image_of_injOn hInj,card_product,card_univ,Fintype.card_bool,Nat.mul_comm]
  · rw [pathColourPairSet,sum_image hInj,sum_product]
    simp only [Fintype.sum_bool, Bool.false_eq_true, ite_true, ite_false, add_zero]
    simp only [sum_add_distrib, sum_const, two_nsmul]
    abel

theorem retain_available_path_pairs (S colours : Finset A) (step : A)
    (hInj : Set.InjOn (fun x : A × Bool => x.1+(if x.2 then step else 0))
      (↑(S ×ˢ (univ : Finset Bool) : Finset (A × Bool)) : Set (A × Bool))) :
    let R := availablePathStarts S colours step
    let W := colours \ pathColourPairSet R step
    R ⊆ S ∧ pathColourPairSet R step ⊆ colours ∧
      (S \ R).card ≤ (pathColourPairSet S step \ colours).card ∧
      W.card ≤ 2*(pathColourPairSet S step ∆ colours).card ∧
      2*R.card+W.card=colours.card ∧
      (∑ z ∈ colours,z)=2 • (∑ x ∈ R,x)+R.card • step+∑ w ∈ W,w := by
  intro R W
  have hSub : R ⊆ S := filter_subset _ _
  have hAvail : pathColourPairSet R step ⊆ colours := by
    intro x hx
    obtain ⟨⟨z,s⟩,hPair,rfl⟩ := mem_image.mp hx
    have hR := (mem_filter.mp (mem_product.mp hPair).1).2
    cases s
    · simpa using hR.1
    · exact hR.2
  let miss (z : A) : Bool := decide (z ∈ colours)
  let lost (z : A) := z+(if miss z then step else 0)
  have hMiss : (S \ R).card ≤ (pathColourPairSet S step \ colours).card := by
    apply card_le_card_of_injOn lost
    · intro z hz
      obtain ⟨hS,hR⟩ := mem_sdiff.mp hz
      have hC : z ∉ colours ∨ z+step ∉ colours := by
        by_contra! h
        exact hR (mem_filter.mpr ⟨hS,h⟩)
      refine mem_sdiff.mpr ⟨mem_image.mpr ⟨(z,miss z),mem_product.mpr ⟨hS,mem_univ _⟩,rfl⟩,?_⟩
      by_cases h : z ∈ colours
      · simpa [lost,miss,h] using hC.resolve_left (by simpa using h)
      · simpa [lost,miss,h] using h
    · intro x hx y hy h
      exact congrArg Prod.fst (@hInj (x,miss x) (mem_product.mpr ⟨(mem_sdiff.mp hx).1,mem_univ _⟩)
        (y,miss y) (mem_product.mpr ⟨(mem_sdiff.mp hy).1,mem_univ _⟩) h)
  have hW : W ⊆ (colours \ pathColourPairSet S step) ∪ pathColourPairSet (S \ R) step := by
    intro z hz
    obtain ⟨hC,hMissing⟩ := mem_sdiff.mp hz
    by_cases h : z ∈ pathColourPairSet S step
    · obtain ⟨⟨x,s⟩,hx,rfl⟩ := mem_image.mp h
      have hxS := (mem_product.mp hx).1
      have hxR : x ∉ R := fun h => hMissing (mem_image_of_mem _ (mem_product.mpr ⟨h,mem_univ s⟩))
      exact mem_union_right _ (mem_image_of_mem _ (mem_product.mpr ⟨mem_sdiff.mpr ⟨hxS,hxR⟩,mem_univ s⟩))
    · exact mem_union_left _ (mem_sdiff.mpr ⟨hC,h⟩)
  have hMono (R' : Finset A) (h : R' ⊆ S) : Set.InjOn (fun x : A × Bool => x.1+(if x.2 then step else 0))
      (↑(R' ×ˢ (univ : Finset Bool) : Finset (A × Bool)) : Set (A × Bool)) :=
    hInj.mono (fun _ hp => mem_product.mpr ⟨h (mem_product.mp hp).1,(mem_product.mp hp).2⟩)
  have hUnpaired : W.card ≤ 2*(pathColourPairSet S step ∆ colours).card := by
    have hh := (card_le_card hW).trans (card_union_le _ _)
    rw [(path_colour_pair_set_card (S \ R) step (hMono _ sdiff_subset)).1] at hh
    have hSymm : (pathColourPairSet S step ∆ colours).card =
        (pathColourPairSet S step \ colours).card+(colours \ pathColourPairSet S step).card := by
      rw [symmDiff_def,card_union_of_disjoint]
      exact disjoint_left.mpr (fun z h h' => (mem_sdiff.mp h).2 (mem_sdiff.mp h').1)
    rw [hSymm]
    omega
  have ⟨hSize,hSum⟩ := path_colour_pair_set_card R step (hMono _ hSub)
  have hRem : W.card+(pathColourPairSet R step).card=colours.card := card_sdiff_add_card_eq_card hAvail
  have hSumRem := sum_sdiff (f := fun z : A => z) hAvail
  refine ⟨hSub,hAvail,hMiss,hUnpaired,by omega,?_⟩
  change (∑ w ∈ W,w)+(∑ z ∈ pathColourPairSet R step,z)=∑ z ∈ colours,z at hSumRem
  rw [← hSumRem,hSum]
  abel

end

end HarmoniousTrees.CompactDense
