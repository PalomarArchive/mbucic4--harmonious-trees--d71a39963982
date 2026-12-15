module

public import HarmoniousTrees.Compact.DensePathRemaining
public import HarmoniousTrees.Compact.DensePathClose
public import HarmoniousTrees.Compact.DensePerturbation

@[expose] public section

/-! Estimate the final change to each part of the ordinary-path matching. -/

open Finset
open scoped Classical BigOperators symmDiff

namespace HarmoniousTrees.CompactDense

open DenseExact

noncomputable section

variable {n : ℕ} [NeZero n]

def expandedPathSample (raw : CyclicParts n) : CyclicParts n :=
  ![univ.image (densePathSlot (raw 0)),raw 1,raw 2]

theorem densePathClosing_card (K L Z : Finset (ZMod n))
    (hSlots : Function.Injective (densePathSlot K))
    (hInside : ∀ x, densePathEven K x ∈ L) (hDisj : Disjoint K L)
    (hL : L.card=5*K.card) (hZ : Z.card=3*K.card) :
    ∀ i, (densePathClosingParts K L Z i).card = 3*K.card := by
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
  intro i
  fin_cases i
  · exact hXE
  · exact hRemain
  · exact hZ

theorem densePathSlot_restrict {K U : Finset (ZMod n)} (hs : U ⊆ K)
    (hSlots : Function.Injective (densePathSlot K)) : Function.Injective (densePathSlot U) := by
  rintro ⟨x,i⟩ ⟨y,j⟩ he
  have h := hSlots (a₁ := (⟨x.val,hs x.property⟩,i)) (a₂ := (⟨y.val,hs y.property⟩,j)) he
  exact Prod.ext (Subtype.ext (congrArg (fun z : K × Fin 3 => z.1.val) h)) (congrArg (fun z : K × Fin 3 => z.2) h)

theorem densePathSlot_loss (K U : Finset (ZMod n)) :
    (univ.image (densePathSlot K) \ univ.image (densePathSlot U)).card ≤ 3*(K \ U).card := by
  have hs : univ.image (densePathSlot K) \ univ.image (densePathSlot U) ⊆
      univ.image (densePathSlot (K \ U)) := by
    intro z hz
    obtain ⟨hl,hr⟩ := mem_sdiff.mp hz
    obtain ⟨⟨x,j⟩,_,rfl⟩ := mem_image.mp hl
    have hn : x.val ∉ U := fun h => hr (mem_image.mpr ⟨(⟨x.val,h⟩,j),mem_univ _,rfl⟩)
    exact mem_image.mpr ⟨(⟨x.val,mem_sdiff.mpr ⟨x.property,hn⟩⟩,j),mem_univ _,rfl⟩
  exact (card_le_card hs).trans (card_image_le.trans_eq (by
    rw [card_univ,Fintype.card_prod,Fintype.card_coe,Fintype.card_fin,Nat.mul_comm]))

theorem densePath_repair_distance (raw A : CyclicParts n) (P : Finset (ZMod n))
    (hP : Disjoint (A 1) P) (hEven : ∀ x, densePathEven (A 0) x ∈ P)
    (hDisj : Disjoint (A 0) (A 1 ∪ P)) (hSlots : Function.Injective (densePathSlot (A 0)))
    (hL : (A 1 ∪ P).card = 5*(A 0).card) (hZ : (A 2).card = 3*(A 0).card)
    {e : ℝ} (hCount : ∀ i, |((expandedPathSample raw i).card : ℝ) - (3*(A 0).card : ℕ)| ≤ e) :
    ∀ i, ((expandedPathSample raw i ∆ densePathClosingParts (A 0) (A 1 ∪ P) (A 2) i).card : ℝ)
      ≤ 2*(3*((pathRepairBan raw A).card : ℝ))+e := by
  intro i
  have hInside (x) : densePathEven (A 0) x ∈ A 1 ∪ P := mem_union_right _ (hEven x)
  refine sampled_sites_consumed_to_symmDiff _ _
    (densePathClosing_card _ _ _ hSlots hInside hDisj hL hZ i) (hCount i) ?_
  have hBan (j : Fin 3) : (raw j \ A j).card ≤ (pathRepairBan raw A).card := by
    apply card_le_card
    fin_cases j
    · exact subset_union_left.trans subset_union_left
    · exact subset_union_right.trans subset_union_left
    · exact subset_union_right
  have hSmall (j : Fin 3) : (raw j \ A j).card ≤ 3*(pathRepairBan raw A).card := by
    have := hBan j
    omega
  have hFree : A 1 ⊆ ((A 1 ∪ P) \ univ.image (densePathSlot (A 0))) := by
    intro y hy
    refine mem_sdiff.mpr ⟨mem_union_left _ hy,?_⟩
    rintro he
    obtain ⟨⟨x,j⟩,_,rfl⟩ := mem_image.mp he
    induction j using Fin.cases with
    | zero =>
      exact disjoint_left.mp hDisj (by simpa [densePathSlot] using x.property)
        (mem_union_left _ hy)
    | succ j => exact disjoint_left.mp hP hy (hEven (x,j))
  have h : (expandedPathSample raw i \ densePathClosingParts (A 0) (A 1 ∪ P) (A 2) i).card ≤
      3*(pathRepairBan raw A).card := by
    fin_cases i
    · exact (densePathSlot_loss _ _).trans (Nat.mul_le_mul_left 3 (hBan 0))
    · exact (card_le_card (sdiff_subset_sdiff (Subset.refl _) hFree)).trans (hSmall 1)
    · exact hSmall 2
  exact_mod_cast h

end
end HarmoniousTrees.CompactDense
