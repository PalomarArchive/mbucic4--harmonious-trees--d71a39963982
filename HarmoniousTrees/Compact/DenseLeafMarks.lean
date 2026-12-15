module

public import HarmoniousTrees.Compact.DenseCorePaths

@[expose] public section

/-! Choose exactly one pending leaf at each designated leaf parent. -/

open Finset
open scoped Classical

namespace HarmoniousTrees.CompactDense

noncomputable section

variable {V : Type*} [Fintype V] [DecidableEq V] (T : SimpleGraph V) [DecidableRel T.Adj]
  [Fintype (skeletonVertices T)]

def neighbouringDenseParents (r : V) : Finset (skeletonVertices T) :=
  (denseLeafParents T).filter (fun v => T.Adj r v.val)

theorem choose_common_leaf_marks (held : skeletonVertices T) (m : ℕ) (hm : 1 < m)
    (hHeld : (T.induce (skeletonVertices T)).degree held ≤ 2)
    (hHub : ∃ r, 2*m ≤ (neighbouringDenseParents T r).card) :
    ∃ (r : skeletonVertices T) (marks : Finset (skeletonVertices T)), marks.card=m ∧
      marks ⊆ denseLeafParents T ∧ held ∉ marks ∧ r ∉ marks ∧ r ≠ held ∧ ∀ v ∈ marks, T.Adj r.val v.val := by
  obtain ⟨r,hr⟩ := hHub
  let available := neighbouringDenseParents T r
  have hSub : available.image Subtype.val ⊆ T.neighborFinset r := by
    intro w hw
    obtain ⟨v,hv,rfl⟩ := mem_image.mp hw
    exact (T.mem_neighborFinset _ _).mpr (mem_filter.mp hv).2
  have hDegree := card_le_card hSub
  rw [card_image_of_injective _ Subtype.val_injective,T.card_neighborFinset_eq_degree] at hDegree
  have hCore : r ∈ skeletonVertices T := by
    intro h
    have hSmall := Set.ncard_le_one_iff_subsingleton.mpr h
    rw [T.ncard_neighborSet] at hSmall
    change 2*m ≤ available.card at hr
    omega
  have hEnough : m ≤ (available.erase held).card := by
    have h := pred_card_le_card_erase (s := available) (a := held)
    change 2*m ≤ available.card at hr
    omega
  have hNe : (⟨r,hCore⟩ : skeletonVertices T) ≠ held := by
    intro h
    let U := T.induce (skeletonVertices T)
    have hCover : available ⊆ U.neighborFinset held := by
      intro v hv
      apply (U.mem_neighborFinset _ _).mpr
      rw [← h]
      exact (mem_filter.mp hv).2
    have hCount := card_le_card hCover
    rw [U.card_neighborFinset_eq_degree] at hCount
    change 2*m ≤ available.card at hr
    change U.degree held ≤ 2 at hHeld
    omega
  obtain ⟨marks,hMarks,hSize⟩ := exists_subset_card_eq hEnough
  refine ⟨⟨r,hCore⟩,marks,hSize,fun v hv => (mem_filter.mp (mem_erase.mp (hMarks hv)).2).1,
    fun h => (mem_erase.mp (hMarks h)).1 rfl,?_,hNe,fun v hv => (mem_filter.mp (mem_erase.mp (hMarks hv)).2).2⟩
  intro h
  exact T.irrefl (mem_filter.mp (mem_erase.mp (hMarks h)).2).2

theorem choose_dispersed_leaf_marks (held : skeletonVertices T) (m common : ℕ)
    (hSize : m+2 ≤ (denseLeafParents T).card)
    (hNoHub : ∀ r, (neighbouringDenseParents T r).card < 2*common) :
    ∃ (r : skeletonVertices T) (marks : Finset (skeletonVertices T)), marks.card=m ∧
      marks ⊆ denseLeafParents T ∧ held ∉ marks ∧ r ∉ marks ∧ r ≠ held ∧
      ∀ u, (marks.filter (fun v => T.Adj u v.val)).card < 2*common := by
  let available := (denseLeafParents T).erase held
  have hEnough : m+1 ≤ available.card := by
    have h := pred_card_le_card_erase (s := denseLeafParents T) (a := held)
    change (denseLeafParents T).card-1 ≤ available.card at h
    omega
  obtain ⟨marks,hMarks,hM⟩ := exists_subset_card_eq (show m ≤ available.card by omega)
  obtain ⟨r,hr,hNot⟩ := exists_mem_notMem_of_card_lt_card (show marks.card<available.card by omega)
  have hSub : marks ⊆ denseLeafParents T := fun v hv => (mem_erase.mp (hMarks hv)).2
  refine ⟨r,marks,hM,hSub,fun h => (mem_erase.mp (hMarks h)).1 rfl,hNot,(mem_erase.mp hr).1,fun u => ?_⟩
  exact (card_le_card (filter_subset_filter _ hSub)).trans_lt (hNoHub u)

theorem choose_distinct_pending_leaves (marks : Finset (skeletonVertices T)) (hMarks : marks ⊆ denseLeafParents T) :
    ∃ (pending : Finset V) (leaf : marks ≃ pending) (parent : pending → ↑(pendingᶜ : Finset V)),
      pending.card=marks.card ∧ Function.Injective parent ∧
      (∀ w : pending, IsLeafAt T w.val (parent w).val) ∧
      ∀ v : marks, (parent (leaf v)).val=v.val.val := by
  have hChoose (v : marks) : ∃ w, IsLeafAt T w v.val.val := (mem_filter.mp (hMarks v.property)).2
  let w (v : marks) := (hChoose v).choose
  have hW (v : marks) : IsLeafAt T (w v) v.val.val := (hChoose v).choose_spec
  have hInj : Function.Injective w := by
    intro a b he
    apply Subtype.ext
    apply Subtype.ext
    exact ((hW a).2 b.val.val (he.symm ▸ (hW b).1)).symm
  let pending := univ.image w
  let leaf : marks ≃ pending := Equiv.ofBijective
    (fun v => ⟨w v,mem_image_of_mem _ (mem_univ _)⟩)
    ⟨fun _ _ h => hInj (congrArg Subtype.val h),fun ⟨_,hv⟩ => by
      obtain ⟨v,_,e⟩ := mem_image.mp hv
      exact ⟨v,Subtype.ext e⟩⟩
  have hCore (v : skeletonVertices T) : v.val ∉ pending := by
    intro h
    obtain ⟨u,_,hu⟩ := mem_image.mp h
    exact leaf_outside_skeleton (hW u) (hu.symm ▸ v.property)
  let parent (x : pending) : ↑(pendingᶜ : Finset V) :=
    ⟨(leaf.symm x).val.val,mem_compl.mpr (hCore (leaf.symm x).val)⟩
  refine ⟨pending,leaf,parent,?_,?_,?_,?_⟩
  · rw [card_image_of_injective _ hInj,card_univ,Fintype.card_coe]
  · intro x y h
    have he : (leaf.symm x).val.val=(leaf.symm y).val.val := congrArg (fun v : ↑(pendingᶜ : Finset V) => v.val) h
    exact leaf.symm.injective (Subtype.ext (Subtype.ext he))
  · intro x
    have h := hW (leaf.symm x)
    have he : w (leaf.symm x)=x.val := congrArg Subtype.val (leaf.apply_symm_apply x)
    rw [he] at h
    exact h
  · intro v
    change (leaf.symm (leaf v)).val.val=v.val.val
    rw [leaf.symm_apply_apply]

end

end HarmoniousTrees.CompactDense
