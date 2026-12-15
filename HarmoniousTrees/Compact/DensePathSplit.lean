module

public import HarmoniousTrees.Compact.DensePathGraph

@[expose] public section

/-! Disjoint six-edge paths with degree-two interiors split the actual edge set. -/

open Finset
open scoped Classical

namespace HarmoniousTrees.CompactDense

noncomputable section

universe u
variable {V : Type u} {I : Type*} [Fintype V] [DecidableEq V] [Fintype I]

def denseInteriorIndex : Fin 3 ⊕ Fin 2 → Fin 7 := Sum.elim ![1,3,5] ![2,4]

theorem denseInteriorIndex_injective : Function.Injective denseInteriorIndex := by decide

theorem denseInteriorIndex_range (j : Fin 7) : (∃ k, denseInteriorIndex k=j) ↔ 0<j.val ∧ j.val<6 := by
  fin_cases j <;> decide

structure DensePathGraphSplit (T : SimpleGraph V) (path : I × Fin 7 ↪ V) where
  old : Type u
  oldEdge : Type u
  vertices : (old ⊕ (I × (Fin 3 ⊕ Fin 2))) ≃ V
  edges : (oldEdge ⊕ (I × Fin 6)) ≃ T.edgeSet
  ends : oldEdge → old × old
  upper : I → old
  lower : I → old
  old_edges : ∀ e, (edges (.inl e)).val =
    s(vertices (.inl (ends e).1),vertices (.inl (ends e).2))
  path_vertices : ∀ i j, vertices (densePathVertexIndex upper lower i j)=path (i,j)
  path_edges : ∀ i j, (edges (.inr (i,j))).val=s(path (i,j.castSucc),path (i,j.succ))

theorem split_dense_paths (T : SimpleGraph V) [DecidableRel T.Adj] (path : I × Fin 7 ↪ V)
    (hPath : ∀ (i : I) (j : Fin 6), T.Adj (path (i,j.castSucc)) (path (i,j.succ)))
    (hInternal : ∀ (i : I) j, 0<j.val → j.val<6 → T.degree (path (i,j))=2) :
    Nonempty (DensePathGraphSplit T path) := by
  let interior : I × (Fin 3 ⊕ Fin 2) → V := fun x => path (x.1,denseInteriorIndex x.2)
  let old := (Set.range interior)ᶜ
  let oldEdge := {e : T.edgeSet // ∀ v ∈ e.val, v ∈ old}
  have hInj : Function.Injective interior := by
    intro x y h
    have he := path.injective h
    exact Prod.ext (congrArg (fun q : I × Fin 7 => q.1) he)
      (denseInteriorIndex_injective (congrArg (fun q : I × Fin 7 => q.2) he))
  have hEnds (i : I) (j : Fin 7) (h : j=0 ∨ j=6) : path (i,j) ∈ old := by
    intro hn
    obtain ⟨⟨k,l⟩,he⟩ := hn
    have he' : denseInteriorIndex l=j := congrArg Prod.snd (path.injective he)
    have hInterior := (denseInteriorIndex_range j).mp ⟨l,he'⟩
    rcases h with rfl | rfl <;> norm_num at hInterior
  let upper (i : I) : old := ⟨path (i,0),hEnds i 0 (Or.inl rfl)⟩
  let lower (i : I) : old := ⟨path (i,6),hEnds i 6 (Or.inr rfl)⟩
  let table : old ⊕ (I × (Fin 3 ⊕ Fin 2)) → V := Sum.elim Subtype.val interior
  have hTable : Function.Bijective table := by
    constructor
    · rintro (u | i) (v | j) h
      · exact congrArg Sum.inl (Subtype.ext h)
      · exact (u.property ⟨j,h.symm⟩).elim
      · exact (v.property ⟨i,h⟩).elim
      · exact congrArg Sum.inr (hInj h)
    · intro v
      by_cases hv : v ∈ Set.range interior
      · obtain ⟨i,rfl⟩ := hv
        exact ⟨.inr i,rfl⟩
      · exact ⟨.inl ⟨v,hv⟩,rfl⟩
  let vertices := Equiv.ofBijective table hTable
  have hEndsOld (e : oldEdge) : ∃ uv : old × old, e.val.val=s(uv.1.val,uv.2.val) := by
    have he := e.property
    generalize h : e.val.val = a at he ⊢
    induction a using Sym2.inductionOn with
    | _ u v =>
      exact ⟨(⟨u,he u (by simp)⟩,⟨v,he v (by simp)⟩),rfl⟩
  let ends (e : oldEdge) := (hEndsOld e).choose
  let edge (x : I × Fin 6) : T.edgeSet :=
    ⟨s(path (x.1,x.2.castSucc),path (x.1,x.2.succ)),hPath x.1 x.2⟩
  have hEdgeInj : Function.Injective edge := by
    rintro ⟨i,j⟩ ⟨k,l⟩ h
    have hE := congrArg Subtype.val h
    change s(path (i,j.castSucc),path (i,j.succ))=s(path (k,l.castSucc),path (k,l.succ)) at hE
    rcases (Sym2.mk_eq_mk_iff (p := (path (i,j.castSucc),path (i,j.succ)))
      (q := (path (k,l.castSucc),path (k,l.succ)))).mp hE with hSame | hFlip
    · have he := path.injective (congrArg Prod.fst hSame)
      exact Prod.ext (congrArg (fun q : I × Fin 7 => q.1) he)
        (Fin.castSucc_injective _ (congrArg (fun q : I × Fin 7 => q.2) he))
    · have h₁ : j.castSucc=l.succ := congrArg Prod.snd (path.injective (congrArg Prod.fst hFlip))
      have h₂ : j.succ=l.castSucc := congrArg Prod.snd (path.injective (congrArg Prod.snd hFlip))
      have hh₁ := congrArg Fin.val h₁
      have hh₂ := congrArg Fin.val h₂
      simp only [Fin.val_castSucc,Fin.val_succ] at hh₁ hh₂
      omega
  have hNeighbour (i : I) (j : Fin 7) (h₀ : 0<j.val) (h₆ : j.val<6) (w : V)
      (hAdj : T.Adj (path (i,j)) w) : ∃ l : Fin 6, (edge (i,l)).val=s(path (i,j),w) := by
    let low : Fin 6 := ⟨j.val-1,by omega⟩
    let high : Fin 6 := ⟨j.val,h₆⟩
    have hLow : low.succ=j := Fin.ext (by dsimp [low]; omega)
    have hHigh : high.castSucc=j := Fin.ext rfl
    have hn : path (i,low.castSucc) ≠ path (i,high.succ) := by
      intro he
      have h := congrArg (fun q : I × Fin 7 => q.2.val) (path.injective he)
      change j.val-1=j.val+1 at h
      omega
    have hPrev : path (i,low.castSucc) ∈ T.neighborFinset (path (i,j)) := by
      apply (T.mem_neighborFinset _ _).mpr
      rw [← hLow]
      exact (hPath i low).symm
    have hNext : path (i,high.succ) ∈ T.neighborFinset (path (i,j)) := by
      apply (T.mem_neighborFinset _ _).mpr
      rw [← hHigh]
      exact hPath i high
    have hSet : ({path (i,low.castSucc),path (i,high.succ)} : Finset V)=T.neighborFinset (path (i,j)) := by
      apply eq_of_subset_of_card_le (insert_subset_iff.mpr ⟨hPrev,singleton_subset_iff.mpr hNext⟩)
      rw [T.card_neighborFinset_eq_degree,hInternal i j h₀ h₆,card_pair hn]
    have hW := (T.mem_neighborFinset _ _).mpr hAdj
    rw [← hSet] at hW
    rcases mem_insert.mp hW with he | he
    · exact ⟨low,by rw [he,← hLow]; exact Sym2.eq_swap⟩
    · exact ⟨high,by rw [mem_singleton.mp he,← hHigh]⟩
  let edgeTable : oldEdge ⊕ (I × Fin 6) → T.edgeSet := Sum.elim Subtype.val edge
  have hNew (i : I) (j : Fin 6) : ¬∀ w ∈ (edge (i,j)).val, w ∈ old := by
    intro h
    let pos := if j.val=0 then j.succ else j.castSucc
    have hM : path (i,pos) ∈ (edge (i,j)).val := by
      dsimp only [pos,edge]
      split
      · exact Sym2.mem_mk_right _ _
      · exact Sym2.mem_mk_left _ _
    have hOld := h _ hM
    have hIndex : ∃ q, denseInteriorIndex q=pos := (denseInteriorIndex_range _).mpr (by
      dsimp only [pos]
      split <;> simp only [Fin.val_succ,Fin.val_castSucc] <;> have := j.isLt <;> omega)
    obtain ⟨q,hq⟩ := hIndex
    exact hOld ⟨(i,q),congrArg (fun z => path (i,z)) hq⟩
  have hEdgeTable : Function.Bijective edgeTable := by
    constructor
    · rintro (u | ⟨i,j⟩) (v | ⟨k,l⟩) h
      · exact congrArg Sum.inl (Subtype.ext h)
      · change u.val=edge (k,l) at h
        exact (hNew k l (h ▸ u.property)).elim
      · change edge (i,j)=v.val at h
        exact (hNew i j (h.symm ▸ v.property)).elim
      · exact congrArg Sum.inr (hEdgeInj h)
    · rintro ⟨a,ha⟩
      by_cases hOld : ∀ v ∈ a, v ∈ old
      · exact ⟨.inl ⟨⟨a,ha⟩,hOld⟩,rfl⟩
      push Not at hOld
      obtain ⟨v,hv,hIn⟩ := hOld
      obtain ⟨w,hw⟩ := Sym2.mem_iff_exists.mp hv
      have hRange : v ∈ Set.range interior := not_not.mp hIn
      obtain ⟨⟨i,j⟩,rfl⟩ := hRange
      obtain ⟨h₀,h₆⟩ := (denseInteriorIndex_range _).mp ⟨j,rfl⟩
      have hAdj : T.Adj (path (i,denseInteriorIndex j)) w := by rwa [hw] at ha
      obtain ⟨l,he⟩ := hNeighbour i _ h₀ h₆ w hAdj
      exact ⟨.inr (i,l),Subtype.ext (he.trans hw.symm)⟩
  let edges := Equiv.ofBijective edgeTable hEdgeTable
  refine ⟨⟨old,oldEdge,vertices,edges,ends,upper,lower,?_ ,?_ ,fun _ _ => rfl⟩⟩
  · exact fun e => (hEndsOld e).choose_spec
  · intro i j
    fin_cases j <;> rfl

end

end HarmoniousTrees.CompactDense
