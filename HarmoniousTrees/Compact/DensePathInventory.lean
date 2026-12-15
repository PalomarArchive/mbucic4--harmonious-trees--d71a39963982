module

public import HarmoniousTrees.Compact.DensePathFillGraph
public import HarmoniousTrees.Compact.DenseVertexStep
public import HarmoniousTrees.MissingColour

@[expose] public section

/-! Recover the exact counts and missing-colour identity for the unlabelled
interiors of the six-edge paths in the original graph. -/

open Finset
open scoped Classical BigOperators

namespace HarmoniousTrees.CompactDense

noncomputable section

variable {V I : Type*} [Fintype V] [DecidableEq V] [Fintype I]
  {G : SimpleGraph V} [DecidableRel G.Adj] {path : I × Fin 7 ↪ V}
  {n : ℕ} [NeZero n]

def densePathInteriorVertices (path : I × Fin 7 ↪ V) : Finset V :=
  univ.image (fun q : I × Fin 5 => path (q.1,q.2.succ.castSucc))

def densePathNewEdge (path : I × Fin 7 ↪ V) (q : I × Fin 6) : Sym2 V :=
  s(path (q.1,q.2.castSucc),path (q.1,q.2.succ))

theorem densePathInterior_iff (path : I × Fin 7 ↪ V) (i : I) (j : Fin 7) :
    path (i,j) ∈ densePathInteriorVertices path ↔ 0<j.val ∧ j.val<6 := by
  constructor
  · intro h
    obtain ⟨⟨k,l⟩,_,he⟩ := mem_image.mp h
    have hh : l.succ.castSucc=j := congrArg Prod.snd (path.injective he)
    rw [← hh]
    simp only [Fin.val_castSucc,Fin.val_succ]
    omega
  · intro h
    let l : Fin 5 := ⟨j.val-1,by omega⟩
    have he : l.succ.castSucc=j := Fin.ext (by simp [l]; omega)
    exact mem_image.mpr ⟨(i,l),mem_univ _,by simp only [he]⟩

theorem DensePathGraphSplit.old_mem (D : DensePathGraphSplit G path) (u : D.old) :
    D.vertices (.inl u) ∈ (densePathInteriorVertices path)ᶜ := by
  apply mem_compl.mpr
  intro h
  obtain ⟨⟨i,j⟩,_,he⟩ := mem_image.mp h
  change path (i,j.succ.castSucc) = _ at he
  rw [← D.path_vertices] at he
  have hBad := D.vertices.injective he
  fin_cases j <;> simp [densePathVertexIndex] at hBad

theorem DensePathGraphSplit.old_edge_mem (D : DensePathGraphSplit G path) (e : D.oldEdge) :
    (D.edges (.inl e)).val ∈ denseUsedEdges G (densePathInteriorVertices path)ᶜ := by
  have h := (D.edges (.inl e)).property
  rw [D.old_edges] at h ⊢
  exact (denseUsedEdges_mk _ _ _ _).mpr ⟨h,D.old_mem _,D.old_mem _⟩

theorem DensePathGraphSplit.new_edges (D : DensePathGraphSplit G path) :
    Function.Injective (densePathNewEdge path) ∧
    G.edgeFinset \ denseUsedEdges G (densePathInteriorVertices path)ᶜ =
      univ.image (densePathNewEdge path) := by
  have hKey (q : I × Fin 6) : (D.edges (.inr q)).val=densePathNewEdge path q :=
    D.path_edges q.1 q.2
  constructor
  · intro p q he
    rw [← hKey,← hKey] at he
    exact Sum.inr.inj (D.edges.injective (Subtype.ext he))
  ext e
  constructor
  · intro he
    obtain ⟨hm,hout⟩ := mem_sdiff.mp he
    let x : G.edgeSet := ⟨e,G.mem_edgeFinset.mp hm⟩
    obtain ⟨u,hu⟩ := D.edges.surjective x
    have h : (D.edges u).val=e := congrArg Subtype.val hu
    rcases u with a | q
    · exact (hout (h ▸ D.old_edge_mem a)).elim
    · exact mem_image.mpr ⟨q,mem_univ _,(hKey q).symm.trans h⟩
  · intro he
    obtain ⟨⟨i,j⟩,_,rfl⟩ := mem_image.mp he
    refine mem_sdiff.mpr ⟨G.mem_edgeFinset.mpr (by rw [← hKey]; exact Subtype.property _),?_⟩
    intro h
    obtain ⟨_,h₁,h₂⟩ := (denseUsedEdges_mk G _ (path (i,j.castSucc)) (path (i,j.succ))).mp h
    rw [mem_compl,densePathInterior_iff] at h₁ h₂
    simp only [Fin.val_castSucc,Fin.val_succ] at h₁ h₂
    omega

def pathUnusedLabels (path : I × Fin 7 ↪ V) (f : V → ZMod n) :=
  univ \ ((densePathInteriorVertices path)ᶜ : Finset V).image f

def pathUnusedColours (G : SimpleGraph V) [DecidableRel G.Adj] (path : I × Fin 7 ↪ V) (f : V → ZMod n) :=
  let S := (densePathInteriorVertices path)ᶜ
  univ.erase (reservedColour G S 2 f) \ denseUsedColours G S f

set_option maxHeartbeats 600000 in
theorem DensePathGraphSplit.inventory (D : DensePathGraphSplit G path) (hTree : G.IsTree)
    (hN : Fintype.card V=n) (K : Finset (ZMod n)) (start : I ≃ K)
    (f : V → ZMod n) (hUpper : ∀ i, f (path (i,0))=(start i).val)
    (hLower : ∀ i, f (path (i,6))=(start i).val+3 • (2 : ZMod n)) :
    let S := (densePathInteriorVertices path)ᶜ
    let L := pathUnusedLabels path f
    let C := pathUnusedColours G path f
    DensePartial G S f → reservedColour G S 2 f ∉ denseUsedColours G S f →
    L.card=5*K.card ∧ C.card=6*K.card ∧
    (∑ z ∈ C,z)=2 • ((∑ x ∈ K,x)+(∑ y ∈ L,y))+(3*K.card) • (2 : ZMod n) := by
  intro S L C hLabel hReserve
  let c := reservedColour G S 2 f
  have hI : Fintype.card I = K.card := (Fintype.card_congr start).trans (Fintype.card_coe _)
  have hVertices : (densePathInteriorVertices path).card=5*K.card := by
    have hInj : Function.Injective (fun q : I × Fin 5 => path (q.1,q.2.succ.castSucc)) := by
      rintro ⟨i,j⟩ ⟨k,l⟩ h
      have he : (i,j.succ.castSucc)=(k,l.succ.castSucc) := path.injective h
      exact Prod.ext (congrArg (fun q : I × Fin 7 => q.1) he)
        (Fin.succ_injective _ (Fin.castSucc_injective _ (congrArg Prod.snd he)))
    rw [densePathInteriorVertices,card_image_of_injective _ hInj,card_univ,Fintype.card_prod,
      Fintype.card_fin,hI,Nat.mul_comm]
  have hL : L.card=5*K.card := by
    change (univ \ S.image f).card=_
    rw [card_sdiff_of_subset (subset_univ _),card_univ,ZMod.card,card_image_of_injOn hLabel.1]
    have hs : S.card+(densePathInteriorVertices path).card = Fintype.card V := card_compl_add_card _
    omega
  have hSub : denseUsedEdges G S ⊆ G.edgeFinset := filter_subset _ _
  obtain ⟨hEdgeInj,hEdges⟩ := D.new_edges
  have hCols : (denseUsedEdges G S).image (edgeSum f) ⊆ univ.erase c := by
    intro x hx
    change c ∉ (denseUsedEdges G S).image (edgeSum f) at hReserve
    exact mem_erase.mpr ⟨fun h => hReserve (h ▸ hx),mem_univ _⟩
  have hC : C.card=6*K.card := by
    change (univ.erase c \ (denseUsedEdges G S).image (edgeSum f)).card=_
    rw [card_sdiff_of_subset hCols,card_image_of_injOn hLabel.2,card_erase_of_mem (mem_univ _),card_univ,ZMod.card]
    have hTreeCard : G.edgeFinset.card+1=n := by
      rw [← Set.ncard_coe_finset,SimpleGraph.coe_edgeFinset]
      simpa only [Nat.card_eq_fintype_card,hN] using hTree.ncard_edgeSet_add_one
    have hCount := congrArg card hEdges
    change (G.edgeFinset \ denseUsedEdges G S).card = _ at hCount
    rw [card_sdiff_of_subset hSub,card_image_of_injective _ hEdgeInj,card_univ,Fintype.card_prod,
      Fintype.card_fin,hI] at hCount
    omega
  refine ⟨hL,hC,?_⟩
  let g (v : V) : ZMod n := if v ∈ S then f v else 0
  have hOld : (∑ e ∈ denseUsedEdges G S,edgeSum g e) = ∑ e ∈ denseUsedEdges G S,edgeSum f e := by
    apply sum_congr rfl
    intro e he
    induction e using Sym2.inductionOn with
    | _ v w =>
      obtain ⟨_,hv,hw⟩ := (denseUsedEdges_mk G S v w).mp he
      simp [edgeSum_mk,g,hv,hw]
  have hNew : (∑ e ∈ G.edgeFinset \ denseUsedEdges G S, edgeSum g e) =
      2 • (∑ x ∈ K,x)+(3*K.card) • (2 : ZMod n) := by
    change G.edgeFinset \ denseUsedEdges G S = _ at hEdges
    rw [hEdges,sum_image hEdgeInj.injOn,Fintype.sum_prod_type]
    have hEach (i : I) : (∑ j : Fin 6,edgeSum g (densePathNewEdge path (i,j))) =
        2 • (start i).val + 3 • (2 : ZMod n) := by
      simp [Fin.sum_univ_succ,densePathNewEdge,edgeSum_mk,g,S,densePathInterior_iff,
        hUpper,hLower,add_assoc]
      ring
    have hStart : (∑ i, (start i).val)=∑ x ∈ K,x :=
      (Fintype.sum_equiv start _ (fun x => x.val) (fun _ => rfl)).trans (sum_attach K id)
    simp_rw [hEach]
    rw [sum_add_distrib,← Finset.smul_sum,hStart,sum_const,card_univ,hI,← mul_smul,Nat.mul_comm]
  have hDeg : (∑ e ∈ G.edgeFinset,edgeSum g e)=∑ v ∈ S,(G.degree v : ZMod n)*f v := by
    rw [sum_edgeSums_eq_sum_degree_mul]
    have hs : (univ : Finset V).filter (fun v => v ∈ S) = S := by ext v; simp
    conv_rhs => rw [← hs,sum_filter]
    apply sum_congr rfl
    intro v _
    by_cases hv : v ∈ S <;> simp [g,hv]
  have hAll := sum_sdiff (f := edgeSum g) hSub
  rw [hNew,hOld,hDeg] at hAll
  have hFree := sum_sdiff (f := id) (subset_univ (S.image f))
  rw [sum_image hLabel.1] at hFree
  have hFreeCols := sum_sdiff (f := id) hCols
  rw [sum_image hLabel.2] at hFreeCols
  have hErase := sum_erase_add (univ : Finset (ZMod n)) id (mem_univ c)
  have hc : c = -(∑ x : ZMod n,x)-(∑ v ∈ S,(G.degree v : ZMod n)*f v)+2*(∑ v ∈ S,f v) := by
    simp only [c,reservedColour,Nat.cast_ofNat,sub_mul,sum_sub_distrib,← mul_sum]
    ring
  change (∑ y ∈ L,y)+(∑ v ∈ S,f v)=∑ x : ZMod n,x at hFree
  change (∑ z ∈ C,z)+(∑ e ∈ denseUsedEdges G S,edgeSum f e)=∑ a ∈ univ.erase c,a at hFreeCols
  change (∑ a ∈ univ.erase c,a)+c=∑ x : ZMod n,x at hErase
  rw [two_nsmul] at hAll ⊢
  linear_combination -hAll-2*hFree+hFreeCols+hErase-hc

end
end HarmoniousTrees.CompactDense
