module

public import HarmoniousTrees.Compact.DensePathMatching
public import HarmoniousTrees.Main

@[expose] public section

/-! Apply the ordinary six-edge path matchings to the remaining vertices and edges of a graph. -/

open Finset

namespace HarmoniousTrees.CompactDense

open DenseExact

noncomputable section

variable {V U I E A : Type*} [Fintype V] [Fintype A] [AddCommGroup A] [DecidableEq A]

def densePathVertexIndex (upper lower : I → U) (x : I) (j : Fin 7) :
    U ⊕ (I × (Fin 3 ⊕ Fin 2)) :=
  ![.inl (upper x),.inr (x,.inl 0),.inr (x,.inr 0),.inr (x,.inl 1),
    .inr (x,.inr 1),.inr (x,.inl 2),.inl (lower x)] j

private def densePathColorSlot : Fin 6 → Fin 3 × Bool :=
  ![(0,false),(0,true),(1,false),(1,true),(2,false),(2,true)]

private theorem densePathColorSlot_injective : Function.Injective densePathColorSlot := by decide

private theorem ordinaryPathColors_slot (step : A) (z : Fin 3 → A) (j : Fin 6) :
    ordinaryPathColors step z j =
      z (densePathColorSlot j).1 + (if (densePathColorSlot j).2 then step else 0) := by
  fin_cases j <;> simp [ordinaryPathColors,densePathColorSlot]

theorem rainbow_from_dense_path_matching (G : SimpleGraph V) (hSize : Fintype.card V=Fintype.card A)
    (vertices : (U ⊕ (I × (Fin 3 ⊕ Fin 2))) ≃ V) (edges : (E ⊕ (I × Fin 6)) ≃ G.edgeSet)
    (oldEnds : E → U × U) (upper lower : I → U)
    (hOldEdges : ∀ e, (edges (.inl e)).val =
      s(vertices (.inl (oldEnds e).1),vertices (.inl (oldEnds e).2)))
    (hPathEdges : ∀ x j, (edges (.inr (x,j))).val =
      s(vertices (densePathVertexIndex upper lower x j.castSucc),
        vertices (densePathVertexIndex upper lower x j.succ)))
    (old : U → A) (start : I → A) (step : A) (hOld : Function.Injective old)
    (hUpper : ∀ x, old (upper x)=start x)
    (hLower : ∀ x, old (lower x)=start x+3 • step)
    (parts : Triple A) (slots : I × Fin 3 ≃ parts 0)
    (hSlots : ∀ x : I × Fin 3, (slots x : A) = start x.1+x.2.val • step)
    (hSlotDisj : Disjoint (parts 0) (parts 1))
    (hFreshFree : ∀ u, old u ∉ parts 1)
    (hFreshEven : ∀ (u : U) (x : I) (j : Fin 2), old u ≠ (slots (x,j.succ) : A))
    (hOldColours : Function.Injective (fun e => old (oldEnds e).1+old (oldEnds e).2))
    (hPairColours : Function.Injective (fun e : parts 2 × Bool =>
      (e.1 : A)+(if e.2 then step else 0)))
    (hColourDisj : ∀ (e : E) (z : parts 2) (s : Bool),
      old (oldEnds e).1+old (oldEnds e).2 ≠ (z : A)+(if s then step else 0))
    (hMatching : PerfectSumMatching parts) :
    ∃ label : V → A, IsRainbowBijection G label ∧ ∀ u, label (vertices (.inl u))=old u := by
  obtain ⟨free,color,hSums⟩ := ordinary_path_slots_of_matching parts start step slots hSlots hMatching
  let table : U ⊕ (I × (Fin 3 ⊕ Fin 2)) → A :=
    Sum.elim old (fun x => x.2.elim (fun j => (free (x.1,j) : A)) (fun j => (slots (x.1,j.succ) : A)))
  let label := table ∘ vertices.symm
  have hLab (q) : label (vertices q) = table q := by simp [label]
  have hFreeInj : Function.Injective (fun x : I × Fin 3 => (free x : A)) :=
    fun x y h => free.injective (Subtype.ext h)
  have hEvenInj : Function.Injective (fun x : I × Fin 2 => (slots (x.1,x.2.succ) : A)) := by
    intro x y h
    have he := slots.injective (Subtype.ext h)
    exact Prod.ext (congrArg (fun q : I × Fin 3 => q.1) he)
      (Fin.succ_injective _ (congrArg (fun q : I × Fin 3 => q.2) he))
  have hTable : Function.Injective table := by
    intro x y h
    rcases x with u | ⟨x,j⟩ <;> rcases y with v | ⟨y,k⟩
    · exact congrArg Sum.inl (hOld h)
    · cases k with
      | inl k =>
        change old u = (free (y,k) : A) at h
        exact (hFreshFree u (h.symm ▸ (free (y,k)).property)).elim
      | inr k => exact (hFreshEven u y k h).elim
    · cases j with
      | inl j =>
        change (free (x,j) : A) = old v at h
        exact (hFreshFree v (h ▸ (free (x,j)).property)).elim
      | inr j => exact (hFreshEven v x j h.symm).elim
    · rcases j with j | j <;> rcases k with k | k
      · have he := hFreeInj h
        exact congrArg (fun q : I × Fin 3 => Sum.inr (q.1,Sum.inl q.2)) he
      · have he : (free (x,j) : A) = (slots (y,k.succ) : A) := h
        exact (disjoint_left.mp hSlotDisj (slots (y,k.succ)).property
          (he ▸ (free (x,j)).property)).elim
      · have he : (slots (x,j.succ) : A) = (free (y,k) : A) := h
        exact (disjoint_left.mp hSlotDisj (slots (x,j.succ)).property
          (he.symm ▸ (free (y,k)).property)).elim
      · have he := hEvenInj (a₁ := (x,j)) (a₂ := (y,k)) h
        exact congrArg (fun q : I × Fin 2 => Sum.inr (q.1,Sum.inr q.2)) he
  have hBij : Function.Bijective label :=
    (Fintype.bijective_iff_injective_and_card label).mpr ⟨hTable.comp vertices.symm.injective,hSize⟩
  have hPathValue (x : I) (j : Fin 7) :
      label (vertices (densePathVertexIndex upper lower x j)) = ordinaryPathLabels (start x) step
        (fun i => (free (x,i) : A)) j := by
    rw [hLab]
    fin_cases j
    · exact hUpper x
    · rfl
    · simpa [table,densePathVertexIndex,ordinaryPathLabels] using hSlots (x,1)
    · rfl
    · simpa [table,densePathVertexIndex,ordinaryPathLabels] using hSlots (x,2)
    · rfl
    · exact hLower x
  have hPathColour (x : I) (j : Fin 6) :
      edgeSum label (edges (.inr (x,j))).val =
      (color (x,(densePathColorSlot j).1) : A) + (if (densePathColorSlot j).2 then step else 0) := by
    rw [hPathEdges,edgeSum_mk,hPathValue,hPathValue,hSums x j,ordinaryPathColors_slot]
  have hOldColour (e : E) :
      edgeSum label (edges (.inl e)).val = old (oldEnds e).1+old (oldEnds e).2 := by
    rw [hOldEdges,edgeSum_mk,hLab,hLab]
    rfl
  have hNewInj : Function.Injective (fun x : I × Fin 6 => edgeSum label (edges (.inr x)).val) := by
    rintro ⟨x,j⟩ ⟨y,k⟩ h
    change edgeSum label (edges (.inr (x,j))).val = edgeSum label (edges (.inr (y,k))).val at h
    rw [hPathColour,hPathColour] at h
    have hKey := hPairColours (a₁ := (color (x,(densePathColorSlot j).1),(densePathColorSlot j).2))
      (a₂ := (color (y,(densePathColorSlot k).1),(densePathColorSlot k).2)) h
    have he := color.injective (congrArg Prod.fst hKey)
    exact Prod.ext (congrArg (fun q : I × Fin 3 => q.1) he) (densePathColorSlot_injective
      (Prod.ext (congrArg (fun q : I × Fin 3 => q.2) he)
        (congrArg (fun q : parts 2 × Bool => q.2) hKey)))
  refine ⟨label,⟨hBij,?_⟩,fun u => hLab (.inl u)⟩
  intro e he f hf hEq
  let x : G.edgeSet := ⟨e,he⟩
  let y : G.edgeSet := ⟨f,hf⟩
  change edgeSum label x.val = edgeSum label y.val at hEq
  rw [← edges.apply_symm_apply x,← edges.apply_symm_apply y] at hEq
  have hKeys : edges.symm x = edges.symm y := by
    generalize hx : edges.symm x = p at hEq ⊢
    generalize hy : edges.symm y = q at hEq ⊢
    rcases p with e | ⟨i,j⟩ <;> rcases q with f | ⟨k,l⟩
    · rw [hOldColour,hOldColour] at hEq
      exact congrArg Sum.inl (hOldColours hEq)
    · rw [hOldColour,hPathColour] at hEq
      exact (hColourDisj _ _ _ hEq).elim
    · rw [hPathColour,hOldColour] at hEq
      exact (hColourDisj _ _ _ hEq.symm).elim
    · exact congrArg Sum.inr (hNewInj hEq)
  exact congrArg Subtype.val (edges.symm.injective hKeys)

end

end HarmoniousTrees.CompactDense
