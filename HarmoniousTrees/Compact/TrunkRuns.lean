module

public import HarmoniousTrees.Compact.TrunkSplits

@[expose] public section

/-! Split an ancestor-closed trunk into maximal linear paths. The sets in
the partition represent edges by their child endpoints. -/

namespace HarmoniousTrees.Compact.ParentDepth

open scoped BigOperators

variable {V : Type*} [Fintype V] [DecidableEq V] (P : ParentDepth V)
  {D H : Finset V}

theorem depth_lt_card (v : V) : P.depth v < Fintype.card V := by
  have h := Finset.card_le_univ (P.segment (P.depth v) v)
  rw [P.segment_card le_rfl] at h
  omega

noncomputable def runLength (hRoot : P.root ∈ P.splitVertices D H) (v : V) : ℕ :=
  P.layer hRoot (P.parent v)+1

noncomputable def run (hRoot : P.root ∈ P.splitVertices D H) (v : V) : Finset V :=
  (Finset.range (P.runLength hRoot v)).image (fun j => P.ancestor j v)

theorem runLength_le_depth (hRoot : P.root ∈ P.splitVertices D H) {v : V}
    (hDepth : 0 < P.depth v) : P.runLength hRoot v ≤ P.depth v := by
  have hLast : P.ancestor (P.depth (P.parent v)) (P.parent v) ∈ P.splitVertices D H := by
    rw [P.ancestor_root]
    exact hRoot
  have hLe := P.layer_le hRoot hLast
  have hParent := P.parent_depth v hDepth
  unfold runLength
  omega

theorem run_last_split (hRoot : P.root ∈ P.splitVertices D H) (v : V) :
    P.ancestor (P.runLength hRoot v) v ∈ P.splitVertices D H := by
  rw [runLength,← P.ancestor_parent]
  exact P.layer_spec hRoot (P.parent v)

theorem run_interior_not_split (hRoot : P.root ∈ P.splitVertices D H) {v : V} {j : ℕ}
    (hj : j < P.runLength hRoot v) (hPos : 0 < j) :
    P.ancestor j v ∉ P.splitVertices D H := by
  intro he
  have heq : j-1+1 = j := by omega
  have h : P.ancestor (j-1) (P.parent v) ∈ P.splitVertices D H := by
    rw [P.ancestor_parent,heq]
    exact he
  have hLe := P.layer_le hRoot h
  unfold runLength at hj
  omega

theorem run_subset (hRoot : P.root ∈ P.splitVertices D H)
    (hClosed : ∀ v ∈ D, 0 < P.depth v → P.parent v ∈ D)
    {v : V} (hv : v ∈ D.erase P.root) : P.run hRoot v ⊆ D.erase P.root := by
  obtain ⟨hne,hvD⟩ := Finset.mem_erase.mp hv
  have hDepth := Nat.pos_of_ne_zero (fun h => hne (P.eq_root v h))
  have hBound := P.runLength_le_depth hRoot hDepth
  intro u hu
  obtain ⟨j,hj,rfl⟩ := Finset.mem_image.mp hu
  have hj' := Finset.mem_range.mp hj
  have hDep := P.depth_ancestor (show j ≤ P.depth v by omega)
  refine Finset.mem_erase.mpr ⟨?_,P.ancestor_closed hClosed hvD (by omega)⟩
  intro he
  rw [he,P.root_depth] at hDep
  omega

theorem run_card (hRoot : P.root ∈ P.splitVertices D H) {v : V} (hv : 0 < P.depth v) :
    (P.run hRoot v).card = P.runLength hRoot v := by
  have hb := P.runLength_le_depth hRoot hv
  rw [run,Finset.card_image_of_injOn,Finset.card_range]
  intro j hj k hk he
  have hj' := Finset.mem_range.mp hj
  have hk' := Finset.mem_range.mp hk
  have h := congrArg P.depth he
  rw [P.depth_ancestor (show j ≤ P.depth v by omega),P.depth_ancestor (show k ≤ P.depth v by omega)] at h
  omega

private theorem run_same_endpoint (hRoot : P.root ∈ P.splitVertices D H)
    (hClosed : ∀ v ∈ D, 0 < P.depth v → P.parent v ∈ D)
    {v w : V} (hv : v ∈ D.erase P.root) (hw : w ∈ D.erase P.root)
    (hvS : v ∈ P.splitVertices D H) (hwS : w ∈ P.splitVertices D H)
    {j k : ℕ} (hj : j < P.runLength hRoot v) (hk : k < P.runLength hRoot w)
    (he : P.ancestor j v = P.ancestor k w) : v = w := by
  induction j generalizing k with
  | zero =>
    cases k with
    | zero => exact he
    | succ k =>
      exact (P.run_interior_not_split hRoot hk (by omega) (he ▸ hvS)).elim
  | succ j ih =>
    cases k with
    | zero =>
      exact (P.run_interior_not_split hRoot hj (by omega) (he.symm ▸ hwS)).elim
    | succ k =>
      have hLeft : P.ancestor j v ∈ D.erase P.root :=
        P.run_subset hRoot hClosed hv (Finset.mem_image.mpr ⟨j,Finset.mem_range.mpr (by omega),rfl⟩)
      have hRight : P.ancestor k w ∈ D.erase P.root :=
        P.run_subset hRoot hClosed hw (Finset.mem_image.mpr ⟨k,Finset.mem_range.mpr (by omega),rfl⟩)
      have hMid : P.ancestor (j+1) v ∈ D :=
        Finset.mem_of_mem_erase (P.run_subset hRoot hClosed hv
          (Finset.mem_image.mpr ⟨j+1,Finset.mem_range.mpr hj,rfl⟩))
      have hUnique := P.single_trunk_child_of_not_split hMid
        (P.run_interior_not_split hRoot hj (by omega))
      have hL : P.ancestor j v ∈ P.trunkChildren D (P.ancestor (j+1) v) :=
        Finset.mem_filter.mpr ⟨hLeft,(P.ancestor_succ j v).symm⟩
      have hR : P.ancestor k w ∈ P.trunkChildren D (P.ancestor (j+1) v) :=
        Finset.mem_filter.mpr ⟨hRight,(P.ancestor_succ k w).symm.trans he.symm⟩
      exact ih (by omega) (by omega) (Finset.card_le_one.mp (by omega : _) _ hL _ hR)

theorem run_covers (hRoot : P.root ∈ P.splitVertices D H)
    (hClosed : ∀ v ∈ D, 0 < P.depth v → P.parent v ∈ D)
    {v : V} (hv : v ∈ D.erase P.root) :
    ∃ w ∈ D.erase P.root, w ∈ P.splitVertices D H ∧ v ∈ P.run hRoot w := by
  classical
  by_cases hs : v ∈ P.splitVertices D H
  · exact ⟨v,hv,hs,Finset.mem_image.mpr ⟨0, Finset.mem_range.mpr (by simp [runLength]),rfl⟩⟩
  · have hUnique := P.single_trunk_child_of_not_split (Finset.mem_of_mem_erase hv) hs
    obtain ⟨child,hChild⟩ := Finset.card_pos.mp (by omega : 0 < (P.trunkChildren D v).card)
    obtain ⟨hIn,hPar⟩ := Finset.mem_filter.mp hChild
    obtain ⟨w,hw,hSplit,hPath⟩ := run_covers hRoot hClosed hIn
    obtain ⟨i,hi,hStep⟩ := Finset.mem_image.mp hPath
    have hi' := Finset.mem_range.mp hi
    have he : P.ancestor (i+1) w = v := (P.ancestor_succ i w).trans ((congrArg P.parent hStep).trans hPar)
    have hlt : i+1 < P.runLength hRoot w := by
      by_contra! hge
      have hEq : i+1 = P.runLength hRoot w := by omega
      exact hs ((hEq ▸ he) ▸ P.run_last_split hRoot w)
    exact ⟨w,hw,hSplit,Finset.mem_image.mpr ⟨i+1,Finset.mem_range.mpr hlt,he⟩⟩
termination_by Fintype.card V-P.depth v
decreasing_by
  have hDepth := P.parent_depth child
    (Nat.pos_of_ne_zero (fun h => (Finset.mem_erase.mp hIn).1 (P.eq_root child h)))
  have h := P.depth_lt_card child
  rw [hPar] at hDepth
  omega

theorem run_partition (hRoot : P.root ∈ P.splitVertices D H)
    (hClosed : ∀ v ∈ D, 0 < P.depth v → P.parent v ∈ D) :
    let ends := (D.erase P.root).filter (fun v => v ∈ P.splitVertices D H)
    ends.biUnion (P.run hRoot) = D.erase P.root ∧
      (ends : Set V).PairwiseDisjoint (P.run hRoot) := by
  intro ends
  constructor
  · ext v
    constructor
    · intro hv
      obtain ⟨w,hw,hv'⟩ := Finset.mem_biUnion.mp hv
      exact P.run_subset hRoot hClosed (Finset.mem_filter.mp hw).1 hv'
    · intro hv
      obtain ⟨w,hw,hs,hr⟩ := P.run_covers hRoot hClosed hv
      exact Finset.mem_biUnion.mpr ⟨w,Finset.mem_filter.mpr ⟨hw,hs⟩,hr⟩
  · intro v hv w hw hne
    apply Finset.disjoint_left.mpr
    intro u hu hu'
    obtain ⟨j,hj,he⟩ := Finset.mem_image.mp hu
    obtain ⟨k,hk,he'⟩ := Finset.mem_image.mp hu'
    obtain ⟨hv',hvS⟩ := Finset.mem_filter.mp hv
    obtain ⟨hw',hwS⟩ := Finset.mem_filter.mp hw
    exact hne (P.run_same_endpoint hRoot hClosed hv' hw' hvS hwS
      (Finset.mem_range.mp hj) (Finset.mem_range.mp hk) (he.trans he'.symm))

end HarmoniousTrees.Compact.ParentDepth
