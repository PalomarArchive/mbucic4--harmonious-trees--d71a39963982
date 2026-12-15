module

public import HarmoniousTrees.Compact.OrdinaryBranches

@[expose] public section

/-! Average the retained branches over the ordinary vertices. The
direct hub leaves and heavy-parent leaves are outside this count. -/

namespace HarmoniousTrees.Compact.ParentDepth

open scoped BigOperators

variable {V : Type*} [Fintype V] [DecidableEq V] (P : ParentDepth V)

def lightPool (core distinguished leaves : Finset V) : Finset V :=
  core ∪ leaves.filter (fun v => P.parent v ∈ core \ distinguished)

theorem lightPool_card (core distinguished leaves : Finset V) (L : ℕ)
    (hLight : ∀ u ∈ core \ distinguished,
      (leaves.filter (fun v => P.parent v = u)).card ≤ L) :
    (P.lightPool core distinguished leaves).card ≤ (L+1)*core.card := by
  have hCount := Finset.sum_card_fiberwise_eq_card_filter leaves (core \ distinguished) P.parent
  have hSmall := Finset.sum_le_sum hLight
  have hSub : core \ distinguished ⊆ core := Finset.sdiff_subset
  calc
    _ ≤ core.card + (leaves.filter (fun v => P.parent v ∈ core \ distinguished)).card :=
      Finset.card_union_le _ _
    _ ≤ core.card + L*(core \ distinguished).card := by
      rw [← hCount]
      simpa [Nat.mul_comm] using Nat.add_le_add_left hSmall core.card
    _ ≤ _ := by
      rw [Nat.add_mul,one_mul,Nat.add_comm]
      exact Nat.add_le_add_right (Nat.mul_le_mul_left L (Finset.card_le_card hSub)) _

theorem bounded_layer_branches_in {D : Finset V} (hg : P.root ∈ D)
    (hClosed : ∀ u ∈ D, 0 < P.depth u → P.parent u ∈ D)
    (roots ambient : Finset V) {i K : ℕ} (hi : 0 < i) (hRoots : ∀ v ∈ roots, P.layer hg v = i)
    (hAmbient : ∀ v ∈ roots, P.descendantSet v ⊆ ambient)
    (hSize : 2*ambient.card ≤ (K+1)*roots.card) :
    ∃ retained : Finset V, retained ⊆ roots ∧ roots.card ≤ 2*retained.card ∧
      (∀ v ∈ retained, (P.descendantSet v).card ≤ K) ∧
      (retained : Set V).PairwiseDisjoint P.descendantSet := by
  let retained := roots.filter (fun v => (P.descendantSet v).card ≤ K)
  have hDis : (roots : Set V).PairwiseDisjoint P.descendantSet :=
    fun v hv w hw hne => P.pos_layer_branches_disjoint hg hClosed hi (hRoots v hv) (hRoots w hw) hne
  refine ⟨retained,Finset.filter_subset _ _,
    card_small_pieces_in roots P.descendantSet ambient K hDis hAmbient hSize,
    fun _ hv => (Finset.mem_filter.mp hv).2,?_⟩
  intro v hv w hw hne
  exact hDis (Finset.mem_filter.mp hv).1 (Finset.mem_filter.mp hw).1 hne

theorem descendant_parent_mem {v w : V} (h : w ∈ P.descendantSet v) (hne : w ≠ v) :
    P.parent w ∈ P.descendantSet v := by
  obtain ⟨j,hj,he⟩ := P.mem_segment.mp (Finset.mem_filter.mp h).2
  have hw : 0 < P.depth w := by
    by_contra! hh
    have h0 : P.depth w = 0 := by omega
    have hj0 : j = 0 := by omega
    subst j
    exact hne he
  have hPos : 0 < j := by
    by_contra! hh
    have h0 : j = 0 := by omega
    subst j
    exact hne he
  have hPar := P.parent_depth w hw
  exact Finset.mem_filter.mpr ⟨Finset.mem_univ _,P.mem_segment.mpr
    ⟨j-1,by omega,by rw [P.ancestor_parent,show j-1+1 = j by omega]; exact he⟩⟩

theorem descendant_mem_of_parent {v w : V} (h : P.parent w ∈ P.descendantSet v)
    (hPos : 0 < P.depth w) : w ∈ P.descendantSet v := by
  obtain ⟨j,hj,he⟩ := P.mem_segment.mp (Finset.mem_filter.mp h).2
  have hD := P.parent_depth w hPos
  exact Finset.mem_filter.mpr ⟨Finset.mem_univ _,P.mem_segment.mpr
    ⟨j+1,by omega,by rwa [← P.ancestor_parent]⟩⟩

theorem outside_branch_in_lightPool {D core distinguished leaves : Finset V}
    (hClosed : ∀ u ∈ D, 0 < P.depth u → P.parent u ∈ D)
    (hD : distinguished ⊆ D) (hCore : ∀ w, w ∉ core → w ∈ leaves ∧ P.parent w ∈ core)
    {v : V} (hv : v ∈ core) (hOutside : v ∉ D) :
    P.descendantSet v ⊆ P.lightPool core distinguished leaves := by
  intro w hw
  by_cases h : w ∈ core
  · exact Finset.mem_union_left _ h
  · obtain ⟨hLeaf,hParent⟩ := hCore w h
    have hParDesc := P.descendant_parent_mem hw (fun he => h (he.symm ▸ hv))
    have hParOut := P.descendant_avoids_trunk hClosed hOutside hParDesc
    exact Finset.mem_union_right _ (Finset.mem_filter.mpr ⟨hLeaf,Finset.mem_sdiff.mpr
      ⟨hParent,fun ht => hParOut (hD ht)⟩⟩)

end HarmoniousTrees.Compact.ParentDepth
