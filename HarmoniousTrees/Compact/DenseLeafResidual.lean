module

public import HarmoniousTrees.Compact.DenseLeafPartialClose
public import HarmoniousTrees.Compact.DenseHeldLeaves
public import HarmoniousTrees.Compact.DensePerturbation

@[expose] public section

/-! The robust leaf matching tolerates missed marks and the sites consumed
by individual repairs. The forbidden set already contains the missing colour. -/

open Finset
open scoped Classical symmDiff

namespace HarmoniousTrees.CompactDense

open DenseExact HallPaige

noncomputable section

variable {V : Type*} [Fintype V] [DecidableEq V] {n : ℕ} [NeZero n]

def missedLeafMarks (marks : Finset V) (f : V → ZMod n) (draw : ZMod n → Fin 3) :=
  marks.filter (fun w => draw (f w) ≠ 1)

def denseLeafMarks (pending : Finset V) (parent : pending → ↑(pendingᶜ : Finset V)) :=
  univ.image (fun x : pending => (parent x).val)

theorem close_dense_leaf_residual (T : SimpleGraph V) [DecidableRel T.Adj] (hTree : T.IsTree)
    (hN : Fintype.card V=n) (pending : Finset V) (parent : pending → ↑(pendingᶜ : Finset V))
    (hParent : Function.Injective parent) (hLeaf : ∀ v : pending, IsLeafAt T v.val (parent v).val)
    (f : V → ZMod n) (hLabel : DensePartial T pendingᶜ f)
    (hReserve : reservedColour T pendingᶜ 1 f ∉ denseUsedColours T pendingᶜ f)
    (hRoots : ∃ r ∈ (pendingᶜ : Finset V), f r=0) (hMarks : ∀ v : pending, f (parent v) ≠ 0)
    (draw : ZMod n → Fin 3) (b e : ℝ) (B : ℕ) (hExact : DenseExactSampleGood (leafZeroSumModel draw) b)
    (hSize : ∀ i, |((leafModel draw i).card : ℝ)-pending.card| ≤ e)
    (hSmall : 2*(B : ℝ)+e ≤ (n : ℝ)^(1-50*b))
    (hMiss : (missedLeafMarks (denseLeafMarks pending parent) f draw).card ≤ B)
    (hCost : (denseHeldBan T pendingᶜ f draw (reservedColour T pendingᶜ 1 f)).card ≤ B) :
    ∃ label : V → ZMod n, IsRainbowBijection T label ∧ ∀ v ∉ pending, label v=f v := by
  let S := (pendingᶜ : Finset V)
  let c := reservedColour T S 1 f
  let forbidden := denseHeldBan T S f draw c
  let A := denseLeafClosingParts T pending parent f
  have hX : ((A 0) \ leafModel draw 0).card ≤ B := by
    let M := missedLeafMarks (denseLeafMarks pending parent) f draw
    have hSub : (A 0) \ leafModel draw 0 ⊆ M.image f := by
      intro x hx
      obtain ⟨h₁,h₂⟩ := mem_sdiff.mp hx
      change x ∈ univ.image (fun v : pending => f (parent v)) at h₁
      obtain ⟨v,_,rfl⟩ := mem_image.mp h₁
      exact mem_image.mpr ⟨(parent v).val,mem_filter.mpr ⟨mem_image_of_mem _ (mem_univ v),
        fun h => h₂ (by simpa [leafModel,sampledSet] using h)⟩,rfl⟩
    exact (card_le_card hSub).trans (card_image_le.trans hMiss)
  have hY : (leafModel draw 1 \ A 1).card ≤ B := by
    refine le_trans (card_le_card (show leafModel draw 1 \ A 1 ⊆ forbidden from ?_)) hCost
    intro x hx
    obtain ⟨h₁,h₂⟩ := mem_sdiff.mp hx
    have h : x ∈ S.image f := by
      by_contra hn
      exact h₂ (mem_sdiff.mpr ⟨mem_univ _,hn⟩)
    exact mem_insert_of_mem (mem_filter.mpr ⟨mem_union_left _ h,by simpa [leafModel,sampledSet] using h₁⟩)
  have hZ : (leafModel draw 2 \ A 2).card ≤ B := by
    refine le_trans (card_le_card (show leafModel draw 2 \ A 2 ⊆ forbidden from ?_)) hCost
    intro x hx
    obtain ⟨h₁,h₂⟩ := mem_sdiff.mp hx
    by_cases he : x=c
    · subst x; exact mem_insert_self _ _
    have hEdges : (leafCoreGraph T pending).edgeFinset=denseUsedEdges T S := by
      ext e
      induction e using Sym2.inductionOn with
      | _ v w =>
        rw [(leafCoreGraph T pending).mem_edgeFinset,SimpleGraph.mem_edgeSet,denseUsedEdges_mk]
        simp only [leafCoreGraph,S,mem_compl]
    have h : x ∈ denseUsedColours T S f := by
      unfold denseUsedColours
      rw [← hEdges]
      by_contra hn
      exact h₂ (mem_sdiff.mpr ⟨mem_erase.mpr ⟨he,mem_univ _⟩,hn⟩)
    exact mem_insert_of_mem (mem_filter.mpr ⟨mem_union_right _ h,by simpa [leafModel,sampledSet] using h₁⟩)
  refine close_dense_leaf_partial T hTree hN pending parent hParent hLeaf f hLabel hReserve
    hRoots hMarks (leafModel draw) b hExact ?_
  intro i hi
  refine le_trans ?_ hSmall
  fin_cases i
  · exact set_difference_count_to_symmDiff _ _ hi (hSize 0) (by exact_mod_cast hX)
  · exact sampled_sites_consumed_to_symmDiff _ _ hi (hSize 1) (by exact_mod_cast hY)
  · exact sampled_sites_consumed_to_symmDiff _ _ hi (hSize 2) (by exact_mod_cast hZ)

end
end HarmoniousTrees.CompactDense
