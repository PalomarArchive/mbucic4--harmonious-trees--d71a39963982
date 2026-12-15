module

public import HarmoniousTrees.Compact.DenseLayOut
public import HarmoniousTrees.RootedOrientation

@[expose] public section

/-! Restrict a rooted tree to the retained vertices and insert temporary parent links for paths. -/

open Finset
open scoped Classical

namespace HarmoniousTrees.CompactDense

noncomputable section

variable {V : Type*} [Fintype V] [DecidableEq V] {T : SimpleGraph V} {r : V}

def denseForestParent (O : RootedOrientation T r) (S : Finset V) (temporary : S → Option S) (v : S) : Option S :=
  if hv : v.val ≠ r then
    if ht : O.parent ⟨v.val,hv⟩ ∈ S then some ⟨O.parent ⟨v.val,hv⟩,ht⟩ else temporary v
  else none

theorem denseForestParent_edge (O : RootedOrientation T r) (hT : T.IsTree)
    (S : Finset V) (temporary : S → Option S) (u v : S) (h : T.Adj u.val v.val) :
    denseForestParent O S temporary u=some v ∨ denseForestParent O S temporary v=some u := by
  obtain ⟨w,he,_⟩ := O.edge_is_parent_edge hT (⟨s(u.val,v.val),h⟩ : T.edgeSet)
  have hE : s(w.val,O.parent w)=s(u.val,v.val) := congrArg Subtype.val he
  rcases (Sym2.mk_eq_mk_iff (p := (w.val,O.parent w)) (q := (u.val,v.val))).mp hE with hPair | hPair
  · have h₁ : w.val=u.val := congrArg Prod.fst hPair
    have h₂ : O.parent w=v.val := congrArg Prod.snd hPair
    have hr : u.val ≠ r := h₁ ▸ w.property
    have hw : (⟨u.val,hr⟩ : {w : V // w ≠ r})=w := Subtype.ext h₁.symm
    have hMem : O.parent ⟨u.val,hr⟩ ∈ S := by rw [hw,h₂]; exact v.property
    left
    rw [denseForestParent,dite_eq_left hr,dite_eq_left hMem]
    congr 1
    exact Subtype.ext ((congrArg O.parent hw).trans h₂)
  · have h₁ : w.val=v.val := congrArg Prod.fst hPair
    have h₂ : O.parent w=u.val := congrArg Prod.snd hPair
    have hr : v.val ≠ r := h₁ ▸ w.property
    have hw : (⟨v.val,hr⟩ : {w : V // w ≠ r})=w := Subtype.ext h₁.symm
    have hMem : O.parent ⟨v.val,hr⟩ ∈ S := by rw [hw,h₂]; exact u.property
    right
    rw [denseForestParent,dite_eq_left hr,dite_eq_left hMem]
    congr 1
    exact Subtype.ext ((congrArg O.parent hw).trans h₂)

theorem denseForestParent_rank (O : RootedOrientation T r) (S : Finset V) (temporary : S → Option S)
    (hTemporary : ∀ u v, temporary v=some u → T.dist u.val r < T.dist v.val r) :
    ∀ v u, denseForestParent O S temporary v=some u → T.dist u.val r < T.dist v.val r := by
  intro v u h
  by_cases hv : v.val=r
  · simp [denseForestParent,hv] at h
  · rw [denseForestParent,dite_eq_left hv] at h
    by_cases ht : O.parent ⟨v.val,hv⟩ ∈ S
    · rw [dite_eq_left ht] at h
      have he : O.parent ⟨v.val,hv⟩=u.val := congrArg Subtype.val (Option.some.inj h)
      have hh := O.parentDistance ⟨v.val,hv⟩
      rw [he] at hh
      change T.dist u.val r+1=T.dist v.val r at hh
      omega
    · rw [dite_eq_right ht] at h
      exact hTemporary u v h

theorem denseForestParent_withheld_vertex_roots (O : RootedOrientation T r) (S : Finset V) (held : V)
    (hOld : ∀ v : S, ∀ hv : v.val ≠ r, O.parent ⟨v.val,hv⟩ ∉ S → O.parent ⟨v.val,hv⟩=held)
    (hChild : ((univ : Finset S).filter (fun v => ∃ hv : v.val ≠ r, O.parent ⟨v.val,hv⟩=held)).card ≤ 1) :
    ((univ : Finset S).filter (fun v => denseForestParent O S (fun _ => none) v=none)).card ≤ 2 := by
  let atRoot := (univ : Finset S).filter (fun v => v.val=r)
  let atHeld := (univ : Finset S).filter (fun v => ∃ hv : v.val ≠ r, O.parent ⟨v.val,hv⟩=held)
  have hRoot : atRoot.card ≤ 1 := by
    apply card_le_one_iff.mpr
    intro u v hu hv
    exact Subtype.ext (((mem_filter.mp hu).2).trans (mem_filter.mp hv).2.symm)
  have hCover : (univ : Finset S).filter (fun v => denseForestParent O S (fun _ => none) v=none) ⊆ atRoot ∪ atHeld := by
    intro v hv
    by_cases h : v.val=r
    · exact mem_union_left _ (mem_filter.mpr ⟨mem_univ _,h⟩)
    · have hp : O.parent ⟨v.val,h⟩ ∉ S := by
        intro ht
        have hh := (mem_filter.mp hv).2
        rw [denseForestParent,dite_eq_left h,dite_eq_left ht] at hh
        cases hh
      exact mem_union_right _ (mem_filter.mpr ⟨mem_univ _,⟨h,hOld v h hp⟩⟩)
  exact (card_le_card hCover).trans ((card_union_le _ _).trans (Nat.add_le_add hRoot hChild))

end

end HarmoniousTrees.CompactDense
