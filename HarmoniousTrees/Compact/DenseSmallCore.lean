module

public import HarmoniousTrees.Compact.DenseGreedyForest
public import HarmoniousTrees.Compact.DenseVertexStep
public import HarmoniousTrees.RootedOrientation

@[expose] public section

/-! Give the marked subforest a rainbow labelling in the first twice-many residues. -/

open Finset
open scoped Classical

namespace HarmoniousTrees.CompactDense

noncomputable section

variable {V : Type*} [Fintype V] [DecidableEq V] {n : ℕ} [NeZero n]

theorem label_dense_small_core (T : SimpleGraph V) [DecidableRel T.Adj] (S : Finset V) (r : V)
    (hr : r ∈ S) (parent : V → Option V) (rank : V → ℕ)
    (hRoot : parent r=none) (hRank : ∀ v w, parent v=some w → rank w < rank v)
    (hEdges : ∀ v w, v ∈ S → w ∈ S → T.Adj v w → parent v=some w ∨ parent w=some v)
    (hN : 2*S.card ≤ n) :
    ∃ f : V → ZMod n, DensePartial T S f ∧ f r=0 ∧ ∀ v ∈ S, (f v).val < 2*S.card := by
  let k := Fintype.card S
  let metric (v : S) := if v.val=r then 0 else rank v.val+1
  let e : Fin k ≃ S := RootedOrientation.increasingEnumeration metric
  have hStrict (v w : S) (he : parent v.val=some w.val) : metric w < metric v := by
    have hv : v.val ≠ r := fun h => by rw [h,hRoot] at he; contradiction
    have h := hRank v.val w.val he
    by_cases hw : w.val=r <;> simp [metric,hv,hw] <;> omega
  let pred (i : Fin k) : Option (Fin k) :=
    if h : ∃ w : S, parent (e i).val=some w.val then some (e.symm h.choose) else none
  have hPred (i : Fin k) (w : S) (h : parent (e i).val=some w.val) : pred i=some (e.symm w) := by
    let hw : ∃ x : S, parent (e i).val=some x.val := ⟨w,h⟩
    dsimp only [pred]
    rw [dite_eq_left hw]
    exact congrArg some (congrArg e.symm (Subtype.ext (Option.some.inj (hw.choose_spec.symm.trans h))))
  have hOrder : Monotone (metric ∘ e) := RootedOrientation.increasingEnumeration_monotone metric
  have hPredRank (i j : Fin k) (h : pred i=some j) : j < i := by
    by_cases hExists : ∃ w : S, parent (e i).val=some w.val
    · dsimp only [pred] at h
      rw [dite_eq_left hExists] at h
      have he : e.symm hExists.choose=j := Option.some.inj h
      have hlt : metric (e j) < metric (e i) := by
        rw [← he,e.apply_symm_apply]
        exact hStrict _ _ hExists.choose_spec
      exact lt_of_not_ge (fun h => hlt.not_ge (hOrder h))
    · dsimp only [pred] at h
      rw [dite_eq_right hExists] at h
      contradiction
  let C := (range (2*S.card)).image (fun t : ℕ => (t : ZMod n))
  have hC : 2*k ≤ C.card := by
    have hCast : Set.InjOn (fun t : ℕ => (t : ZMod n)) (range (2*S.card) : Set ℕ) := by
      intro u hu v hv h
      have he := congrArg ZMod.val h
      rw [ZMod.val_natCast_of_lt ((mem_range.mp hu).trans_le hN),
        ZMod.val_natCast_of_lt ((mem_range.mp hv).trans_le hN)] at he
      exact he
    rw [card_image_of_injOn hCast,card_range]
    simp only [k,Fintype.card_coe,le_refl]
  have hZ : 0 ∈ C := by
    have hPos := card_pos.mpr ⟨r,hr⟩
    exact mem_image.mpr ⟨0,mem_range.mpr (by omega),Nat.cast_zero⟩
  obtain ⟨lab,hLab,hBox,hZero,hColour⟩ := greedily_label_ordered_forest pred hPredRank C hC hZ
  let f (v : V) := if hv : v ∈ S then lab (e.symm ⟨v,hv⟩) else 0
  have hF (v : S) : f v.val=lab (e.symm v) := by simp [f,v.property]
  have hF' (i : Fin k) : f (e i).val=lab i := by rw [hF,e.symm_apply_apply]
  have hColourAt (a : Sym2 V) (ha : a ∈ denseUsedEdges T S) :
      ∃ i : Fin k, (pred i).isSome ∧ a=s((e i).val,(e ((pred i).getD i)).val) := by
    induction a using Sym2.inductionOn with
    | _ u v =>
      obtain ⟨hAdj,hu,hv⟩ := (denseUsedEdges_mk T S u v).mp ha
      let U : S := ⟨u,hu⟩
      let W : S := ⟨v,hv⟩
      rcases hEdges u v hu hv hAdj with h | h
      · have hp : pred (e.symm U)=some (e.symm W) := hPred _ W (by simpa only [e.apply_symm_apply] using h)
        exact ⟨e.symm U,by simp [hp],by simp [hp,U,W]⟩
      · have hp : pred (e.symm W)=some (e.symm U) := hPred _ U (by simpa only [e.apply_symm_apply] using h)
        exact ⟨e.symm W,by simp [hp],by simpa [hp,U,W] using (show s(u,v)=s(v,u) from Sym2.eq_swap)⟩
  have hZeroIndex : (e.symm ⟨r,hr⟩).val=0 := by
    let j : Fin k := e.symm ⟨r,hr⟩
    let z : Fin k := ⟨0,j.pos⟩
    have h := hOrder (show z ≤ j by exact Nat.zero_le j.val)
    change metric (e z) ≤ metric (e j) at h
    have hR : e j=(⟨r,hr⟩ : S) := e.apply_symm_apply _
    rw [hR,show metric (⟨r,hr⟩ : S)=0 by simp [metric]] at h
    have hEq : (e z).val=r := by
      by_contra hne
      simp [metric,hne] at h
    have hE : e z=e j := (Subtype.ext hEq).trans hR.symm
    exact (congrArg Fin.val (e.injective hE)).symm
  refine ⟨f,⟨?_,?_⟩,?_,?_⟩
  · intro v hv w hw he
    have hh := hLab ((hF ⟨v,hv⟩).symm.trans (he.trans (hF ⟨w,hw⟩)))
    exact congrArg Subtype.val (e.symm.injective hh)
  · intro a ha b hb h
    obtain ⟨i,hi,rfl⟩ := hColourAt a ha
    obtain ⟨j,hj,rfl⟩ := hColourAt b hb
    simp only [edgeSum_mk,hF'] at h
    have he := hColour hi hj h
    rw [he]
  · rw [show f r=lab (e.symm ⟨r,hr⟩) from hF ⟨r,hr⟩]
    exact hZero _ hZeroIndex
  · intro v hv
    obtain ⟨j,hj,he⟩ := mem_image.mp (hBox (e.symm ⟨v,hv⟩))
    rw [show f v=lab (e.symm ⟨v,hv⟩) from hF ⟨v,hv⟩,← he,
      ZMod.val_natCast_of_lt ((mem_range.mp hj).trans_le hN)]
    exact mem_range.mp hj

end

end HarmoniousTrees.CompactDense
