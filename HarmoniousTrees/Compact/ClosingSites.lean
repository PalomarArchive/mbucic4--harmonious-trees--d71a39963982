module

public import HarmoniousTrees.Compact.OrdinaryClosing

@[expose] public section

/-! Expose the labels of an integral closing through graph-friendly
lists for its three groups, ordinary path, and hub interval. -/

namespace HarmoniousTrees.Compact.IntegralClosing

open RootedChains TwoRootedChains ClosingLayout

variable {g : Fin 3 → ClosingGroup} {ordinary : List ℤ} {negative : Fin 3 → List ℤ}
  {S : Finset ℤ} {A B : ℤ} (Q : IntegralClosing g ordinary negative S A B)

def input (i : Fin 3) : ℤ := Q.coordinates i + inputOffset (output Int.add 0 ordinary) i

def evalSite : SignedSite g (closingOffsets ordinary Q.capacity) negative → ℤ :=
  signedValue g (output Int.add 0 ordinary) (closingOffsets ordinary Q.capacity) negative
    Q.coordinates Q.parameters

noncomputable def reserved : Finset ℤ :=
  Finset.univ.image Q.evalSite

def groupRows (i : Fin 3) : List ℤ :=
  ((g i).rows.map (evalRaw (Q.input i) (Q.parameters i))) ++
    (negative i).map (fun o => o-Q.parameters i)

def groupIndex (i : Fin 3) (k : Fin (Q.groupRows i).length) :
    SignedSite g (closingOffsets ordinary Q.capacity) negative :=
  if h : k.val < (g i).rows.length then
    Sum.inl (Sum.inl ⟨i,⟨k.val,h⟩⟩)
  else
    Sum.inr ⟨i,⟨k.val-(g i).rows.length,by
      have hK := k.isLt
      simp only [groupRows,List.length_append,List.length_map] at hK
      omega⟩⟩

theorem groupIndex_eval (i : Fin 3) (k : Fin (Q.groupRows i).length) :
    Q.evalSite (Q.groupIndex i k) = (Q.groupRows i).get k := by
  by_cases h : k.val < (g i).rows.length
  · rw [groupIndex,dite_eq_left h]
    change evalRaw (Q.input i) (Q.parameters i) ((g i).rows.get ⟨k.val,h⟩) = _
    rw [List.get_eq_getElem,List.get_eq_getElem]
    unfold groupRows
    exact (by rw [List.getElem_append_left
      (show k.val < ((g i).rows.map (evalRaw (Q.input i) (Q.parameters i))).length by simpa),
      List.getElem_map])
  · rw [groupIndex,dite_eq_right h]
    change (negative i).get _-Q.parameters i = _
    rw [List.get_eq_getElem,List.get_eq_getElem]
    unfold groupRows
    simp only [List.getElem_append_right
      (show ((g i).rows.map (evalRaw (Q.input i) (Q.parameters i))).length ≤ k.val by
        simpa only [List.length_map] using Nat.le_of_not_gt h),List.getElem_map,List.length_map]

theorem groupIndex_occupied {i j : Fin 3} {k : Fin (Q.groupRows i).length}
    {l : Fin (Q.groupRows j).length} (h : Q.groupIndex i k = Q.groupIndex j l) : i = j := by
  by_cases hk : k.val < (g i).rows.length <;> by_cases hl : l.val < (g j).rows.length
  · simp only [groupIndex,dite_eq_left hk,dite_eq_left hl,Sum.inl.injEq,Sigma.mk.injEq] at h
    exact h.1
  · simp only [groupIndex,dite_eq_left hk,dite_eq_right hl,reduceCtorEq] at h
  · simp only [groupIndex,dite_eq_right hk,dite_eq_left hl,reduceCtorEq] at h
  · simp only [groupIndex,dite_eq_right hk,dite_eq_right hl,Sum.inr.injEq,Sigma.mk.injEq] at h
    exact h.1

theorem groupIndex_injective (i : Fin 3) : Function.Injective (Q.groupIndex i) := by
  intro k l h
  by_cases hk : k.val < (g i).rows.length <;> by_cases hl : l.val < (g i).rows.length
  · simp only [groupIndex,dite_eq_left hk,dite_eq_left hl,Sum.inl.injEq,Sigma.mk.injEq,
      heq_eq_eq,true_and,Fin.mk.injEq] at h
    exact Fin.ext h
  · simp only [groupIndex,dite_eq_left hk,dite_eq_right hl,reduceCtorEq] at h
  · simp only [groupIndex,dite_eq_right hk,dite_eq_left hl,reduceCtorEq] at h
  · simp only [groupIndex,dite_eq_right hk,dite_eq_right hl,Sum.inr.injEq,Sigma.mk.injEq,
      heq_eq_eq,true_and,Fin.mk.injEq] at h
    exact Fin.ext (by omega)

theorem groupRows_nodup (i : Fin 3) : (Q.groupRows i).Nodup := by
  apply List.nodup_iff_injective_get.mpr
  intro k l h
  apply Q.groupIndex_injective i
  apply Q.sites_injective
  change Q.evalSite (Q.groupIndex i k) = Q.evalSite (Q.groupIndex i l)
  rwa [Q.groupIndex_eval,Q.groupIndex_eval]

theorem groupRows_site {i : Fin 3} {z : ℤ} (h : z ∈ Q.groupRows i) :
    ∃ k : Fin (Q.groupRows i).length, Q.evalSite (Q.groupIndex i k) = z := by
  obtain ⟨k,rfl⟩ := List.mem_iff_get.mp h
  exact ⟨k,Q.groupIndex_eval i k⟩

theorem groupRows_fresh {i : Fin 3} {z : ℤ} (h : z ∈ Q.groupRows i) : z ∉ S := by
  obtain ⟨k,rfl⟩ := Q.groupRows_site h
  exact Q.sites_fresh (Q.groupIndex i k)

theorem groupRows_protected {i : Fin 3} {z : ℤ} (h : z ∈ Q.groupRows i) :
    z ∈ Q.reserved := by
  obtain ⟨k,rfl⟩ := Q.groupRows_site h
  exact Finset.mem_image_of_mem _ (Finset.mem_univ (Q.groupIndex i k))

theorem groupRows_disjoint {i j : Fin 3} (hij : i ≠ j) :
    (Q.groupRows i).Disjoint (Q.groupRows j) := by
  intro z hi hj
  obtain ⟨k,hk⟩ := Q.groupRows_site hi
  obtain ⟨l,hl⟩ := Q.groupRows_site hj
  exact hij (Q.groupIndex_occupied (Q.sites_injective (hk.trans hl.symm)))

def axisIndex (i : Fin 3) (k : Fin ((closingOffsets ordinary Q.capacity) i).length) :
    SignedSite g (closingOffsets ordinary Q.capacity) negative :=
  Sum.inl (Sum.inr ⟨i,k⟩)

theorem axisIndex_ne_groupIndex {i j : Fin 3}
    (k : Fin ((closingOffsets ordinary Q.capacity) i).length) (l : Fin (Q.groupRows j).length) :
    Q.axisIndex i k ≠ Q.groupIndex j l := by
  unfold axisIndex groupIndex
  split <;> simp

def pathRows : List ℤ := labels Int.add (Q.coordinates 0) ordinary

theorem pathRows_site {z : ℤ} (h : z ∈ Q.pathRows) :
    ∃ k : Fin ((closingOffsets ordinary Q.capacity) 0).length,
      Q.evalSite (Q.axisIndex 0 k) = z := by
  have he : Q.pathRows = (labels Int.add 0 ordinary).map (Q.coordinates 0+·) := by
    simpa only [add_zero,pathRows] using labels_translate (Q.coordinates 0) 0 ordinary
  rw [he,List.mem_map] at h
  obtain ⟨d,hd,rfl⟩ := h
  obtain ⟨k,rfl⟩ := List.mem_iff_get.mp hd
  exact ⟨k,rfl⟩

theorem intervalRows_site {z : ℤ} (h : z ∈ Q.interval.arrows.map Prod.fst) :
    ∃ k : Fin ((closingOffsets ordinary Q.capacity) 1).length,
      Q.evalSite (Q.axisIndex 1 k) = z := by
  obtain ⟨k,hk⟩ := List.mem_iff_get.mp (Q.interval_in_reserved z h)
  refine ⟨k,?_⟩
  change Q.coordinates 1 + (reservedOffsets Q.capacity).get k = z
  rw [hk]
  omega

theorem pathRows_fresh {z : ℤ} (h : z ∈ Q.pathRows) : z ∉ S := by
  obtain ⟨k,rfl⟩ := Q.pathRows_site h
  exact Q.sites_fresh (Q.axisIndex 0 k)

theorem intervalRows_fresh {z : ℤ} (h : z ∈ Q.interval.arrows.map Prod.fst) : z ∉ S := by
  obtain ⟨k,rfl⟩ := Q.intervalRows_site h
  exact Q.sites_fresh (Q.axisIndex 1 k)

theorem pathRows_nodup (h : (labels Int.add 0 ordinary).Nodup) : Q.pathRows.Nodup := by
  have he := labels_translate (Q.coordinates 0) 0 ordinary
  rw [add_zero] at he
  change (labels Int.add (Q.coordinates 0) ordinary).Nodup
  rw [he]
  exact h.map (fun _ _ => add_left_cancel)

theorem pathRows_ne_groupRows {i : Fin 3} :
    Q.pathRows.Disjoint (Q.groupRows i) := by
  intro z ht hg
  obtain ⟨k,hk⟩ := Q.pathRows_site ht
  obtain ⟨l,hl⟩ := Q.groupRows_site hg
  exact Q.axisIndex_ne_groupIndex k l (Q.sites_injective (hk.trans hl.symm))

theorem intervalRows_ne_groupRows {i : Fin 3} :
    (Q.interval.arrows.map Prod.fst).Disjoint (Q.groupRows i) := by
  intro z ht hg
  obtain ⟨k,hk⟩ := Q.intervalRows_site ht
  obtain ⟨l,hl⟩ := Q.groupRows_site hg
  exact Q.axisIndex_ne_groupIndex k l (Q.sites_injective (hk.trans hl.symm))

theorem pathRows_ne_intervalRows :
    Q.pathRows.Disjoint (Q.interval.arrows.map Prod.fst) := by
  intro z hp hi
  obtain ⟨k,hk⟩ := Q.pathRows_site hp
  obtain ⟨l,hl⟩ := Q.intervalRows_site hi
  have he := Q.sites_injective (hk.trans hl.symm)
  have hh : (0 : Fin 3) = 1 := by
    simp only [axisIndex,Sum.inl.injEq,Sum.inr.injEq,Sigma.mk.injEq] at he
    exact he.1
  contradiction

end HarmoniousTrees.Compact.IntegralClosing
