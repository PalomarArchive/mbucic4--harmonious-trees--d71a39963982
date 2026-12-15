module

public import HarmoniousTrees.LeafMatching

@[expose] public section

/-! Extend a partial rainbow labelling by one successful batch at a forest level. -/

namespace HarmoniousTrees.CompactDense

variable {V I A : Type*} [AddCommGroup A] {G : SimpleGraph V}

theorem extend_dense_successful_batch (core : Set V) (old : core → A) (hOldInj : Function.Injective old)
    (hOldColours : HasDistinctEdgeSums (G.induce core) old)
    (chosen : I ↪ V) (parent : I → core) (values : I → A)
    (hChosen : ∀ i, chosen i ∉ core)
    (hParent : ∀ i, G.Adj (chosen i) (parent i).val)
    (hOnly : ∀ i v, v ∈ core ∪ Set.range chosen → G.Adj (chosen i) v → v=(parent i).val)
    (hInj : Function.Injective values) (hFresh : ∀ i, values i ∉ Set.range old)
    (hCols : Function.Injective (fun i => values i+old (parent i)))
    (hColourFresh : ∀ (i : I) (e : (G.induce core).edgeSet), values i+old (parent i) ≠ edgeSum old e.val) :
    let used : Set V := core ∪ Set.range chosen
    ∃ label : used → A, Function.Injective label ∧ HasDistinctEdgeSums (G.induce used) label ∧
      (∀ v : core, label ⟨v.val,Or.inl v.property⟩=old v) ∧
      (∀ i, label ⟨chosen i,Or.inr ⟨i,rfl⟩⟩=values i) ∧
      Set.range (fun e : (G.induce used).edgeSet => edgeSum label e.val) =
        Set.range (fun e : (G.induce core).edgeSet => edgeSum old e.val) ∪
        Set.range (fun i => values i+old (parent i)) := by
  classical
  let used : Set V := core ∪ Set.range chosen
  let pending : Set used := {v | v.val ∉ core}
  let leafOf (i : I) : pending := ⟨⟨chosen i,Or.inr ⟨i,rfl⟩⟩,hChosen i⟩
  have hLeafBij : Function.Bijective leafOf := by
    constructor
    · intro i j he
      exact chosen.injective (congrArg (fun w : pending => w.val.val) he)
    · intro w
      obtain ⟨i,hi⟩ := w.val.property.resolve_left w.property
      exact ⟨i,Subtype.ext (Subtype.ext hi)⟩
  let index := Equiv.ofBijective leafOf hLeafBij
  let e : ((G.induce used).induce pendingᶜ) ≃g G.induce core := by
    refine ⟨⟨fun v => ⟨v.val.val,not_not.mp v.property⟩,
      fun w => ⟨⟨w.val,Or.inl w.property⟩,not_not.mpr w.property⟩,fun _ => rfl,fun _ => rfl⟩,?_⟩
    intro a b
    rfl
  let owner (w : pending) := e.symm (parent (index.symm w))
  let before := old ∘ e
  let incoming (w : pending) := values (index.symm w)
  have hOwner (w : pending) : IsLeafAt (G.induce used) w.val (owner w).val := by
    have he : chosen (index.symm w) = w.val.val :=
      congrArg (fun z : pending => z.val.val) (index.apply_symm_apply w)
    constructor
    · change G.Adj w.val.val (parent (index.symm w)).val
      exact he ▸ hParent (index.symm w)
    · intro x hx
      apply Subtype.ext
      change G.Adj w.val.val x.val at hx
      exact hOnly _ x.val x.property (he.symm ▸ hx)
  have hRows : Set.range before = Set.range old := e.surjective.range_comp _
  have hUsedColours :
      Set.range (fun a : ((G.induce used).induce pendingᶜ).edgeSet => edgeSum before a.val) =
      Set.range (fun a : (G.induce core).edgeSet => edgeSum old a.val) := by
    have he (a : ((G.induce used).induce pendingᶜ).edgeSet) : edgeSum before a.val = edgeSum old (e.mapEdgeSet a).val :=
      edgeSum_comp e old a.val
    rw [show (fun a : ((G.induce used).induce pendingᶜ).edgeSet => edgeSum before a.val) =
      (fun a : (G.induce core).edgeSet => edgeSum old a.val) ∘ e.mapEdgeSet from funext he]
    exact e.mapEdgeSet.surjective.range_comp _
  have hColour (w : pending) : incoming w+before (owner w) = values (index.symm w)+old (parent (index.symm w)) := by
    change _ + old (e (e.symm _)) = _
    rw [e.apply_symm_apply]
  obtain ⟨label,hInj,hDistinct,hOld,hNew,hRange⟩ := extend_injective_leaf_labelling pending owner
    hOwner before (hOldInj.comp e.injective) (hOldColours.comp_iso e) incoming
    (hInj.comp index.symm.injective) (fun w h => hFresh _ (hRows ▸ h))
    (fun a b h => index.symm.injective (hCols ((hColour a).symm.trans (h.trans (hColour b)))))
    (fun w edge h => hColourFresh (index.symm w) (e.mapEdgeSet edge)
      ((hColour w).symm.trans (h.trans (edgeSum_comp e old edge.val))))
  refine ⟨label,hInj,hDistinct,fun v => hOld (e.symm v),fun i => ?_,?_⟩
  · change label (leafOf i).val = _
    rw [hNew (leafOf i)]
    change values (index.symm (index i))=values i
    rw [index.symm_apply_apply]
  · rw [hRange,hUsedColours,show (fun w : pending => incoming w+before (owner w)) =
      (fun i : I => values i+old (parent i)) ∘ index.symm from funext hColour,
      index.symm.surjective.range_comp]

end HarmoniousTrees.CompactDense
