module

public import HarmoniousTrees.Compact.DenseVertexStep

@[expose] public section

/-! Relate finite partial labellings to the induced graph on their labelled vertices. -/

open Finset
open scoped Classical

namespace HarmoniousTrees.CompactDense

noncomputable section

variable {V A : Type*} [Fintype V] [DecidableEq V] [AddCommGroup A] [DecidableEq A]

theorem dense_used_edge_equiv (T : SimpleGraph V) [DecidableRel T.Adj] (S : Finset V) :
    ∃ e : (T.induce (S : Set V)).edgeSet ≃ denseUsedEdges T S, ∀ a, (e a).val=a.val.map Subtype.val := by
  have hSub (a : (T.induce (S : Set V)).edgeSet) : a.val.map Subtype.val ∈ denseUsedEdges T S := by
    obtain ⟨a,ha⟩ := a
    revert ha
    induction a using Sym2.inductionOn with
    | _ v w => exact fun ha => (denseUsedEdges_mk T S _ _).mpr ⟨ha,v.property,w.property⟩
  let f (a : (T.induce (S : Set V)).edgeSet) : denseUsedEdges T S := ⟨a.val.map Subtype.val,hSub a⟩
  have hInj : Function.Injective f := fun a b h => Subtype.ext (Sym2.map.injective Subtype.val_injective (congrArg Subtype.val h))
  have hSurj : Function.Surjective f := by
    rintro ⟨a,ha⟩
    revert ha
    induction a using Sym2.inductionOn with
    | _ v w =>
      intro h
      obtain ⟨hAdj,hv,hw⟩ := (denseUsedEdges_mk T S _ _).mp h
      let v' : (S : Set V) := ⟨v,hv⟩
      let w' : (S : Set V) := ⟨w,hw⟩
      exact ⟨⟨s(v',w'),hAdj⟩,rfl⟩
  exact ⟨Equiv.ofBijective f ⟨hInj,hSurj⟩,fun _ => rfl⟩

theorem dense_partial_iff_induced (T : SimpleGraph V) [DecidableRel T.Adj] (S : Finset V) (f : V → A) :
    DensePartial T S f ↔ Function.Injective (fun v : (S : Set V) => f v.val) ∧
      HasDistinctEdgeSums (T.induce (S : Set V)) (fun v : (S : Set V) => f v.val) := by
  obtain ⟨e,he⟩ := dense_used_edge_equiv T S
  let old (v : (S : Set V)) := f v.val
  have hSum (a : (T.induce (S : Set V)).edgeSet) : edgeSum old a.val=edgeSum f (e a).val := by
    rw [he]
    exact edgeSum_comp Subtype.val f a.val
  constructor
  · rintro ⟨hF,hColour⟩
    refine ⟨fun v w h => Subtype.ext (hF v.property w.property h),?_⟩
    intro a ha b hb h
    have hh : e ⟨a,ha⟩ = e ⟨b,hb⟩ := Subtype.ext (hColour (e ⟨a,ha⟩).property (e ⟨b,hb⟩).property
      ((hSum ⟨a,ha⟩).symm.trans (h.trans (hSum ⟨b,hb⟩))))
    exact congrArg Subtype.val (e.injective hh)
  · rintro ⟨hF,hColour⟩
    refine ⟨fun v hv w hw h => congrArg Subtype.val (hF (a₁ := ⟨v,hv⟩) (a₂ := ⟨w,hw⟩) h),?_⟩
    intro a ha b hb h
    obtain ⟨u,hu⟩ := e.surjective ⟨a,ha⟩
    obtain ⟨v,hv⟩ := e.surjective ⟨b,hb⟩
    have hEq (u : (T.induce (S : Set V)).edgeSet) (a : Sym2 V) (ha : a ∈ denseUsedEdges T S)
        (hE : e u=⟨a,ha⟩) : edgeSum old u.val=edgeSum f a := (hSum u).trans (congrArg (fun x => edgeSum f x.val) hE)
    have hOld : edgeSum old u.val=edgeSum old v.val :=
      (hEq u a ha hu).trans (h.trans (hEq v b hb hv).symm)
    have heq := hColour u.property v.property hOld
    exact congrArg Subtype.val (hu.symm.trans ((congrArg e (Subtype.ext heq)).trans hv))

end

end HarmoniousTrees.CompactDense
