module

public import HarmoniousTrees.Compact.ExactSumSample
public import HarmoniousTrees.Compact.DensePathBalance
public import HarmoniousTrees.Compact.DensePathGraph

@[expose] public section

/-! Convert the corrected path residual to equal-sized matching parts. -/

open Finset
open scoped BigOperators Classical symmDiff

namespace HarmoniousTrees.CompactDense

open DenseExact HallPaige

noncomputable section

variable {n : ℕ} [NeZero n]

def densePathSlot (K : Finset (ZMod n)) (x : K × Fin 3) : ZMod n :=
  x.1.val+x.2.val • (2 : ZMod n)

def densePathEven (K : Finset (ZMod n)) (x : K × Fin 2) : ZMod n :=
  densePathSlot K (x.1,x.2.succ)

def densePathClosingParts (K L Z : Finset (ZMod n)) : CyclicParts n :=
  let X := univ.image (densePathSlot K)
  ![X,L \ X,Z]

theorem ordinary_path_matching_of_residual (K L Z : Finset (ZMod n))
    (hSlots : Function.Injective (densePathSlot K))
    (hInside : ∀ x, densePathEven K x ∈ L) (hDisj : Disjoint K L)
    (hL : L.card=5*K.card) (hZ : Z.card=3*K.card) (hSum : pathResidualSum K L Z=0)
    (hZero : 0 ∉ K) (hZero' : 0 ∉ L) (raw : CyclicParts n) (b : ℝ)
    (hGood : DenseExactSampleGood (flipThird raw) b)
    (hDist : ∀ i, ((raw i ∆ densePathClosingParts K L Z i).card : ℝ) ≤ (n : ℝ)^(1-50*b)) :
    let A := densePathClosingParts K L Z
    ∃ slots : K × Fin 3 ≃ A 0, (∀ x, (slots x : ZMod n)=densePathSlot K x) ∧
      Disjoint (A 0) (A 1) ∧ PerfectSumMatching A := by
  intro A
  let X := univ.image (densePathSlot K)
  let E := univ.image (densePathEven K)
  have hSub : E ⊆ L := by intro x hx; obtain ⟨u,_,rfl⟩ := mem_image.mp hx; exact hInside u
  have hAway : Disjoint K E := hDisj.mono_right hSub
  have hLayout : X=K ∪ E := by
    ext y
    constructor
    · intro hy
      obtain ⟨⟨u,j⟩,_,rfl⟩ := mem_image.mp hy
      induction j using Fin.cases with
      | zero => exact mem_union_left _ (by simpa [densePathSlot] using u.property)
      | succ j => exact mem_union_right _ (mem_image_of_mem (densePathEven K) (mem_univ (u,j)))
    · intro hy
      rcases mem_union.mp hy with h | h
      · exact mem_image.mpr ⟨(⟨y,h⟩,0),mem_univ _,by simp [densePathSlot]⟩
      · obtain ⟨⟨u,j⟩,_,rfl⟩ := mem_image.mp h
        exact mem_image_of_mem (densePathSlot K) (mem_univ (u,j.succ))
  have hRemove : L \ X=L \ E := by
    rw [hLayout]
    ext x
    simp only [mem_sdiff,mem_union,not_or]
    exact ⟨fun h => ⟨h.1,h.2.2⟩,fun ⟨h,e⟩ => ⟨h,fun k => disjoint_left.mp hDisj k h,e⟩⟩
  have hXE : X.card=3*K.card := by
    rw [card_image_of_injective _ hSlots,card_univ,Fintype.card_prod,Fintype.card_coe,Fintype.card_fin,Nat.mul_comm]
  have hEven : Function.Injective (densePathEven K) := by
    intro x y h
    have hEq := hSlots h
    exact Prod.ext (congrArg (fun q : K × Fin 3 => q.1) hEq)
      (Fin.succ_injective _ (congrArg (fun q : K × Fin 3 => q.2) hEq))
  have hE : E.card=2*K.card := by
    rw [card_image_of_injective _ hEven,card_univ,Fintype.card_prod,Fintype.card_coe,Fintype.card_fin,Nat.mul_comm]
  have hRemain : (L \ X).card=3*K.card := by
    rw [hRemove,card_sdiff_of_subset hSub,hE,hL]
    omega
  have hBalance : (∑ x ∈ X,x)+(∑ y ∈ L \ X,y)=∑ z ∈ Z,z := by
    rw [hRemove,hLayout,sum_union hAway]
    have hPart := sum_sdiff (f := fun x : ZMod n => x) hSub
    unfold pathResidualSum at hSum
    linear_combination hSum+hPart
  let slots : K × Fin 3 ≃ A 0 := Equiv.ofBijective
    (fun x => ⟨densePathSlot K x,mem_image_of_mem _ (mem_univ _)⟩)
    ⟨fun x y h => hSlots (congrArg Subtype.val h),fun ⟨_,hz⟩ => by
      obtain ⟨w,_,h⟩ := mem_image.mp hz
      exact ⟨w,Subtype.ext h⟩⟩
  have hMatch : PerfectSumMatching A := by
    refine sum_matching_of_robust_sample hGood ?_ hBalance ?_ ?_ hDist
    · intro i
      fin_cases i
      · rfl
      · exact hRemain.trans hXE.symm
      · exact hZ.trans hXE.symm
    · change 0 ∉ X
      rw [hLayout]
      exact fun h => (mem_union.mp h).elim hZero (fun he => hZero' (hSub he))
    · exact fun h => hZero' (mem_sdiff.mp h).1
  refine ⟨slots,fun _ => rfl,?_,hMatch⟩
  exact disjoint_left.mpr (fun _ hx hy => (mem_sdiff.mp hy).2 hx)

end

end HarmoniousTrees.CompactDense
