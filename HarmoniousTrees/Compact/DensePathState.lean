module

public import HarmoniousTrees.Compact.DensePathGraphClose
public import HarmoniousTrees.Compact.DenseLaneRepair

@[expose] public section

/-! Read the three starts of each reserved path from its four already labelled positions. -/

open Finset
open scoped BigOperators Classical ZMod

namespace HarmoniousTrees.CompactDense

open PathDraw

noncomputable section

variable {V I : Type*} [Fintype V] [DecidableEq V] [Fintype I]
  {T : SimpleGraph V} [DecidableRel T.Adj] {path : I × Fin 7 ↪ V} {A : Finset V}
  {n : ℕ} [NeZero n] {f : V → ZMod n} {d : ZMod n → PathCoin}

def pathEvenIndex (j : Fin 4) : Fin 7 := ⟨2*j.val,by omega⟩

def pathBase (path : I × Fin 7 ↪ V) := (densePathInteriorVertices path)ᶜ

def pathHeads (path : I × Fin 7 ↪ V) (f : V → ZMod n) := univ.image (fun i => f (path (i,0)))

structure PathState (T : SimpleGraph V) [DecidableRel T.Adj] (path : I × Fin 7 ↪ V)
    (A : Finset V) (d : ZMod n → PathCoin) (f : V → ZMod n) : Prop where
  labelled : DensePartial T A f
  reserved : reservedColour T A 2 f ∉ denseUsedColours T A f
  base : pathBase path ⊆ A
  even : ∀ i j, path (i,pathEvenIndex j) ∈ A
  shift : ∀ i j, f (path (i,pathEvenIndex j)) = f (path (i,0))+j.val • (2:ZMod n)
  good : ∀ i, f (path (i,0)) ∈ starts d ∪ Y d
  zero : ∃ r ∈ pathBase path, f r=0 ∧ ∀ i, path (i,0) ≠ r

namespace PathState

variable (H : PathState T path A d f)

include H

theorem head_inj : Function.Injective (fun i => f (path (i,0))) := by
  intro i j he
  have hi : path (i,0) ∈ A := H.even i 0
  have hj : path (j,0) ∈ A := H.even j 0
  exact congrArg Prod.fst (path.injective (H.labelled.1 hi hj he))

theorem head_count : (pathHeads path f).card = Fintype.card I := by
  rw [pathHeads,card_image_of_injective _ H.head_inj,card_univ]

def start : I ≃ pathHeads path f := Equiv.ofBijective
  (fun i => ⟨f (path (i,0)),mem_image_of_mem _ (mem_univ _)⟩)
  ⟨fun _ _ h => H.head_inj (congrArg Subtype.val h),fun ⟨_,hx⟩ => by
    obtain ⟨i,_,he⟩ := mem_image.mp hx
    exact ⟨i,Subtype.ext he⟩⟩

theorem nonzero : 0 ∉ pathHeads path f := by
  rintro h
  obtain ⟨i,_,he⟩ := mem_image.mp h
  obtain ⟨r,hr,h0,hne⟩ := H.zero
  exact hne i (H.labelled.1 (show path (i,0) ∈ A from H.even i 0) (H.base hr) (he.trans h0.symm))

theorem slots : Function.Injective (densePathSlot (pathHeads path f)) := by
  rintro ⟨x,j⟩ ⟨y,l⟩ he
  obtain ⟨i,rfl⟩ := H.start.surjective x
  obtain ⟨k,rfl⟩ := H.start.surjective y
  have hh : f (path (i,pathEvenIndex j.castSucc)) = f (path (k,pathEvenIndex l.castSucc)) := by
    rw [H.shift,H.shift]
    exact he
  have eq := path.injective (H.labelled.1 (H.even _ _) (H.even _ _) hh)
  have eq' : 2*j.val=2*l.val := congrArg (fun z : I × Fin 7 => z.2.val) eq
  exact Prod.ext (congrArg H.start (congrArg Prod.fst eq)) (Fin.ext (show j.val = l.val by omega))

theorem even_image (x : pathHeads path f × Fin 2) :
    densePathEven (pathHeads path f) x ∈ A.image f ∧
    densePathEven (pathHeads path f) x ∈ pathUnusedLabels path f := by
  obtain ⟨x,j⟩ := x
  obtain ⟨i,rfl⟩ := H.start.surjective x
  let t := j.succ.castSucc
  have he : f (path (i,pathEvenIndex t)) = densePathEven (pathHeads path f) (H.start i,j) := H.shift i t
  refine ⟨mem_image.mpr ⟨_,H.even i t,he⟩,mem_sdiff.mpr ⟨mem_univ _,?_⟩⟩
  intro hh
  obtain ⟨w,hw,hf⟩ := mem_image.mp hh
  have eq := H.labelled.1 (H.base hw) (H.even i t) (hf.trans he.symm)
  apply (mem_compl.mp hw)
  rw [eq,densePathInterior_iff]
  simp only [pathEvenIndex,t,Fin.val_castSucc,Fin.val_succ]
  omega

theorem used_sub : denseUsedColours T (pathBase path) f ⊆ denseUsedColours T A f := by
  apply image_mono
  intro e he
  obtain ⟨h,h'⟩ := mem_filter.mp he
  exact mem_filter.mpr ⟨h,h'.trans H.base⟩

theorem restrict (hI : ∀ i j, 0 < j.val → j.val < 6 → T.degree (path (i,j)) = 2) :
    DensePartial T (pathBase path) f ∧
    reservedColour T (pathBase path) 2 f ∉ denseUsedColours T (pathBase path) f := by
  have hSub : denseUsedEdges T (pathBase path) ⊆ denseUsedEdges T A := by
    intro e he
    obtain ⟨h,h'⟩ := mem_filter.mp he
    exact mem_filter.mpr ⟨h,h'.trans H.base⟩
  have hC : reservedColour T (pathBase path) 2 f = reservedColour T A 2 f := by
    unfold reservedColour
    congr 1
    refine sum_subset H.base ?_
    intro v hv hn
    have hh : v ∈ densePathInteriorVertices path := by simpa [pathBase] using hn
    obtain ⟨⟨i,j⟩,_,rfl⟩ := mem_image.mp hh
    simp only [hI i j.succ.castSucc (by simp) (by simp; omega),sub_self,zero_mul]
  rw [hC]
  exact ⟨⟨H.labelled.1.mono (coe_subset.mpr H.base),H.labelled.2.mono (coe_subset.mpr hSub)⟩,
    fun h => H.reserved (H.used_sub h)⟩

end PathState

end

end HarmoniousTrees.CompactDense
