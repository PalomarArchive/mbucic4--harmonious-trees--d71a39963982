module

public import HarmoniousTrees.Compact.DenseRunBundles

@[expose] public section

/-! At the boundary of a selected path only the lower stub can see an extra labelled position. -/

open Finset
open scoped BigOperators Classical ZMod

namespace HarmoniousTrees.CompactDense

noncomputable section

variable {V I : Type*} [Fintype V] [DecidableEq V] [Fintype I]
  {T : SimpleGraph V} [DecidableRel T.Adj] {r : V} {M n : ℕ}
  {L : TreeLayers T r M}

namespace CleanRuns

variable (P : CleanRuns L I) (H : HeldPair T)

theorem in_expansion {i : I} {j : Fin 9} (hv : P.run (i,j) ∈ P.expand (P.region H)) :
    j.val ≤ 1 ∨ j.val = 8 ∨ j.val%2 = 1 := by
  obtain ⟨v,hv,hx⟩ := mem_biUnion.mp hv
  rcases P.bundle_cases hx with he|⟨k,l,_,he⟩
  · have h := (P.region_iff H i j).mp (he.symm ▸ hv)
    tauto
  have h : j.val = 2*(l.val+1)+1 := congrArg (fun z : I × Fin 9 => z.2.val) (P.run.injective he)
  omega

theorem extra_adj (i) (j : Fin 3) {v} (hv : v ∈ P.expand (P.region H))
    (he : T.Adj (P.even i j.succ) v) : v = P.tail i ∧ j.val = 2 := by
  rcases P.neighbours i (pathEvenIndex j.succ) he with h|h
  · have h' := P.in_expansion H (h ▸ hv : P.run (i,(pathEvenIndex j.succ).castSucc.castSucc) ∈ _)
    simp only [pathEvenIndex,Fin.val_castSucc,Fin.val_succ] at h'
    omega
  · have h' := P.in_expansion H (h ▸ hv : P.run (i,(pathEvenIndex j.succ).succ.succ) ∈ _)
    simp only [pathEvenIndex,Fin.val_succ] at h'
    have hj : j = 2 := Fin.ext (by change j.val=2; omega)
    subst j
    exact ⟨h,rfl⟩

theorem parent_case (hr : r ∈ skeletonVertices T)
    {v u} (hv : v ∈ P.region H) (hp : L.parent v=some u) :
    u ∈ P.region H ∨ ∃ i, v=P.tail i ∧ u=P.even i 3 := by
  by_cases hu : u ∈ P.removed
  · obtain ⟨⟨i,j⟩,_,rfl⟩ := mem_image.mp hu
    right
    rcases P.neighbours i j.succ (L.adjacent _ _ hp).symm with he|he
    · have ha : L.parent (P.path (i,j.succ)) = some v := by
        rw [he]
        exact P.parent i j.succ.castSucc
      have hd := L.distance _ _ ha
      exfalso
      exact (Nat.lt_of_succ_le hd.le).asymm (Nat.lt_of_succ_le (L.distance _ _ hp).le)
    · have h := (P.region_iff H i j.succ.succ.succ).mp (he ▸ hv)
      simp only [Fin.val_succ] at h
      have hj : j = 5 := Fin.ext (by change j.val=5; omega)
      subst j
      exact ⟨i,he,rfl⟩
  exact .inl (mem_sdiff.mpr ⟨mem_compl.mpr hu,H.not_held (L.parent_not_leaf hr hp)⟩)

theorem base_inside : pathBase P.path ⊆ insert H.w (insert H.v (P.expand (P.region H))) := by
  intro x hx
  by_cases h : x ∈ H.keep
  · rcases mem_insert.mp h with h|h
    · exact mem_insert_of_mem (mem_insert.mpr (.inl h))
    · exact mem_insert.mpr (.inl (mem_singleton.mp h))
  apply mem_insert_of_mem
  apply mem_insert_of_mem
  by_cases he : x ∈ P.removed
  · obtain ⟨⟨i,j⟩,_,rfl⟩ := mem_image.mp he
    have hh := mem_compl.mp hx
    rw [densePathInterior_iff] at hh
    have hj : j = 5 := Fin.ext (by simp only [Fin.val_succ] at hh; change j.val=5; omega)
    subst j
    exact mem_biUnion.mpr ⟨_,P.head_mem H i,P.bundle_even i 3⟩
  exact P.expand_self _ (mem_sdiff.mpr ⟨mem_compl.mpr he,h⟩)

theorem root_base : r ∈ pathBase P.path := by
  apply mem_compl.mpr
  intro h
  obtain ⟨⟨i,j⟩,_,he⟩ := mem_image.mp h
  exact P.path_ne_root i j.succ.castSucc he

theorem even_inside (i j) : P.even i j ∈ P.expand (P.region H) :=
  mem_biUnion.mpr ⟨_,P.head_mem H i,P.bundle_even i j⟩

end CleanRuns

end

end HarmoniousTrees.CompactDense
