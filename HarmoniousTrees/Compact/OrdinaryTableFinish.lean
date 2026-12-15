module

public import HarmoniousTrees.Compact.ProfileQuotas
public import HarmoniousTrees.Compact.OrdinaryFinish
public import HarmoniousTrees.Compact.OrdinaryLightProfile
public import HarmoniousTrees.Compact.ReservoirTerminalGraph

@[expose] public section

/-! Finish a profile directly from its restored row tables. The count
spent at each hub is read from the table, so the exact residual quotas
agree with the asymptotic displacement calculation. -/

namespace HarmoniousTrees.Compact.HubProfile

open Filter
open scoped BigOperators Topology

variable {n : ℕ → ℕ} {G : ∀ i, SimpleGraph (Fin (n i))} (p : HubProfile n G)

structure OrdinaryIntegerTable (i : ℕ) (hT : (G i).IsTree) (L : MultiHubLabels p.limit) (C K : ℕ) where
  rows : PartialRows (ParentDepth.ofTree hT (p.hubs i L.root)).parent (p.hubs i L.root)
  least : ℤ
  upper : ℤ
  actual : rows.temporary = ∅
  balanced : rows.Balanced least
  covers : ∀ v ∈ p.offHubVertices i, v ∈ rows.used
  hubValues : ∀ j, rows.value (p.hubs i j) = L.label j
  range : ∀ x ∈ rows.rows.map Prod.snd, x ∈ Set.Icc least upper
  span : upper-least ≤ (C*(p.offHubVertices i).card : ℕ)
  draw : ∀ j, ((directLeavesFinset (G i) (p.hubs i j)) ∩ rows.used.toFinset).card ≤
    K*(p.offHubVertices i).card

namespace OrdinaryIntegerTable

variable {p} {i C K : ℕ} {hT : (G i).IsTree} {L : MultiHubLabels p.limit}
  (R : OrdinaryIntegerTable p i hT L C K)

noncomputable def drawn (j : Fin p.count) : ℕ :=
  ((directLeavesFinset (G i) (p.hubs i j)) ∩ R.rows.used.toFinset).card

noncomputable def unused (j : Fin p.count) : Finset (Fin (n i)) :=
  (directLeavesFinset (G i) (p.hubs i j)) \ R.rows.used.toFinset

theorem drawn_le (j : Fin p.count) :
    R.drawn j ≤ leafNeighbourCount (G i) (p.hubs i j) := by
  simpa [drawn,directLeavesFinset_card] using Finset.card_le_card
    (Finset.inter_subset_left (s₁ := directLeavesFinset (G i) (p.hubs i j))
      (s₂ := R.rows.used.toFinset))

theorem unused_card (j : Fin p.count) :
    (R.unused j).card = leafNeighbourCount (G i) (p.hubs i j)-R.drawn j := by
  rw [unused,Finset.card_sdiff,directLeavesFinset_card,drawn,Finset.inter_comm]

def usedSet : Set (Fin (n i)) := {v | v ∈ R.rows.used}

theorem unused_spec (j : Fin p.count) (v : Fin (n i)) :
    v ∈ R.unused j ↔ IsLeafAt (G i) v (p.hubs i j) ∧ v ∉ R.rows.used := by
  simp [unused]

theorem unused_disjoint {a b : Fin p.count} (h : a ≠ b) : Disjoint (R.unused a) (R.unused b) :=
  Disjoint.mono Finset.sdiff_subset Finset.sdiff_subset (directLeavesFinset_disjoint ((p.hubs i).injective.ne h))

theorem unused_iff (v : Fin (n i)) :
    v ∉ R.rows.used ↔ ∃ j, v ∈ R.unused j := by
  constructor
  · intro hv
    have he : v ∉ p.offHubVertices i := fun h => hv (R.covers v h)
    obtain ⟨j,_,hj⟩ := Finset.mem_biUnion.mp (by
      by_contra h
      exact he (Finset.mem_sdiff.mpr ⟨Finset.mem_univ _,h⟩))
    exact ⟨j,(R.unused_spec j v).mpr ⟨mem_directLeavesFinset.mp hj,hv⟩⟩
  · rintro ⟨j,hj⟩
    exact ((R.unused_spec j v).mp hj).2

noncomputable def selected (L : MultiHubLabels p.limit) : List (Fin p.count) :=
  L.positive :: L.negativeIndices.toList

private theorem selected_nodup : (selected L).Nodup := by
  refine List.nodup_cons.mpr ⟨?_,L.negativeIndices.nodup_toList⟩
  simp [L.mem_negativeIndices]

private theorem selected_mem (j : Fin p.count) : j ∈ selected L ↔ j ≠ L.root := by
  simp only [selected,List.mem_cons,Finset.mem_toList,L.mem_negativeIndices]
  exact ⟨fun h => h.elim (fun e => e.symm ▸ L.different) And.left,
    fun h => or_iff_not_imp_left.mpr (fun he => ⟨h,he⟩)⟩

noncomputable def pendingList : List (Fin (n i)) :=
  (selected L).flatMap (fun j => (R.unused j).toList)

theorem pendingList_nodup : R.pendingList.Nodup := by
  apply List.nodup_flatMap.mpr
  exact ⟨fun j _ => (R.unused j).nodup_toList, selected_nodup.imp (fun {a b} h =>
    List.disjoint_left.mpr (fun _ hx hy => Finset.disjoint_left.mp (R.unused_disjoint h)
      (Finset.mem_toList.mp hx) (Finset.mem_toList.mp hy)))⟩

theorem pendingList_mem (v : Fin (n i)) :
    v ∈ R.pendingList ↔ v ∉ R.unused L.root ∧ v ∉ R.rows.used := by
  rw [pendingList,List.mem_flatMap]
  constructor
  · rintro ⟨j,hj,hv⟩
    have ht := Finset.mem_toList.mp hv
    exact ⟨fun h => Finset.disjoint_left.mp (R.unused_disjoint ((selected_mem j).mp hj)) ht h,
      (R.unused_spec j v).mp ht |>.2⟩
  · rintro ⟨hn,hu⟩
    obtain ⟨j,hj⟩ := (R.unused_iff v).mp hu
    have he : j ≠ L.root := fun h => hn (h ▸ hj)
    exact ⟨j,(selected_mem j).mpr he,Finset.mem_toList.mpr hj⟩

theorem quotaShifts_match (hHub : ∀ j, p.hubs i j ∈ skeletonVertices (G i)) :
    let q := fun j => leafNeighbourCount (G i) (p.hubs i j)-R.drawn j
    R.pendingList.map (R.rows.value ∘ (ParentDepth.ofTree hT (p.hubs i L.root)).parent) =
      quotaShifts L.B (q L.positive) (L.negativeQuotas q) := by
  classical
  intro q
  have hAt (j : Fin p.count) :
      (R.unused j).toList.map (R.rows.value ∘ (ParentDepth.ofTree hT (p.hubs i L.root)).parent) =
        List.replicate (q j) (L.label j) := by
    have he : ((R.unused j).toList.map (R.rows.value ∘ (ParentDepth.ofTree hT (p.hubs i L.root)).parent)) =
        (R.unused j).toList.map (fun _ => L.label j) := by
      apply List.map_congr_left
      intro v hv
      have hLeaf := ((R.unused_spec j v).mp (Finset.mem_toList.mp hv)).1
      change R.rows.value ((ParentDepth.ofTree hT (p.hubs i L.root)).parent v) = _
      rw [parent_of_direct_leaf i hT (hHub L.root) (mem_directLeavesFinset.mpr hLeaf),R.hubValues]
    rw [he]
    change List.map (Function.const _ (L.label j)) _ = _
    rw [List.map_const,Finset.length_toList,R.unused_card]
  rw [pendingList,selected,List.flatMap_cons,List.map_append,hAt,L.positiveShift,List.map_flatMap]
  simp only [quotaShifts,negativeShifts,MultiHubLabels.negativeQuotas,List.map_map]
  congr 1
  rw [← List.flatMap_def]
  apply List.flatMap_congr
  intro j hj
  rw [hAt]
  have hh := (L.mem_negativeIndices _).mp (Finset.mem_toList.mp hj)
  have hNeg := (L.negativeRange j hh.1 hh.2).2
  dsimp only [Function.comp_apply]
  rw [show -((L.label j).natAbs : ℤ) = L.label j by omega]

theorem finish (hHub : ∀ j, p.hubs i j ∈ skeletonVertices (G i)) :
    let q := fun j => leafNeighbourCount (G i) (p.hubs i j)-R.drawn j
    0 < (quotaShifts L.B (q L.positive) (L.negativeQuotas q)).sum →
    ((C*(p.offHubVertices i).card+1 : ℕ):ℤ)+((L.B:ℤ)-1)*
      ((q L.positive-reservedPos L.B (L.negativeQuotas q) : ℕ):ℤ) ≤ (q L.root:ℤ) →
    ∃ label : Fin (n i) → ZMod (n i), IsRainbowBijection (G i) label := by
  classical
  intro q hSum hHoles
  let root := p.hubs i L.root
  let O := RootedOrientation.ofTree hT root
  let zeros := (R.unused L.root : Set (Fin (n i)))
  let excluded := R.usedSetᶜ
  have hRoot : root ∈ R.usedSet := R.rows.root_used
  have hSub : zeros ⊆ excluded := fun v hv => ((R.unused_spec L.root v).mp hv).2
  let hub : (excludedᶜ : Set (Fin (n i))) := ⟨root,not_not.mpr hRoot⟩
  have hRanges : (excludedᶜ : Set (Fin (n i))) = R.rows.retained := compl_compl R.usedSet
  let iso : (G i).induce excludedᶜ ≃g (G i).induce R.rows.retained :=
    ⟨Set.equivOfEq hRanges, Iff.rfl⟩
  let old : (excludedᶜ : Set (Fin (n i))) → ℤ := fun v => R.rows.value v.val
  have hOldEq : old = (fun v : R.rows.retained => R.rows.value v.val) ∘ iso := rfl
  obtain ⟨hInj,hTree,hMem,hBal⟩ := R.rows.to_induced_integer_labelling hT O
    (fun v => ParentDepth.ofTree_parent_eq hT v.property) R.actual R.balanced
  let residual := residualLeaves zeros excludedᶜ
  have hRaw (v : Fin (n i)) : v ∈ R.pendingList ↔ v ∉ zeros ∧ v ∉ (excludedᶜ : Set (Fin (n i))) := by
    rw [R.pendingList_mem]
    simp [excluded,zeros,usedSet]
  obtain ⟨keys,hKeys,hCover,hVal⟩ := residual_leaf_keys R.pendingList R.pendingList_nodup hRaw
  let toParent (v : residual) : (excludedᶜ : Set (Fin (n i))) := by
    have hV : v.val.val ∉ R.rows.used := fun h => v.property (not_not.mpr h)
    let j := ((R.unused_iff _).mp hV).choose
    exact ⟨p.hubs i j,not_not.mpr (R.covers _ (p.core_subset_offHub i ((p.core_mem_iff i _).mpr (hHub j))))⟩
  have hLeaf (v : residual) : IsLeafAt (G i) v.val.val (toParent v).val := by
    have hv : v.val.val ∉ R.rows.used := fun h => v.property (not_not.mpr h)
    exact ((R.unused_spec _ _).mp (((R.unused_iff _).mp hv).choose_spec)).1
  have hParentEq (v : residual) :
      (ParentDepth.ofTree hT root).parent v.val.val = (toParent v).val :=
    parent_of_direct_leaf i hT (hHub L.root) (mem_directLeavesFinset.mpr (hLeaf v))
  have hDraw :
      (quotaShifts L.B (q L.positive) (L.negativeQuotas q)).Perm (keys.map (old ∘ toParent)) := by
    apply List.Perm.of_eq
    rw [← R.quotaShifts_match hHub, ← hVal,List.map_map]
    apply List.map_congr_left
    intro v hv
    exact congrArg R.rows.value (hParentEq v)
  have hGraph : ((G i).induce excludedᶜ).IsTree :=
    induce_compl_leaves_isTree hT excluded ⟨root,hub.property⟩ (fun v hv => by
      obtain ⟨j,hj⟩ := (R.unused_iff v).mp hv
      exact ((R.unused_spec j v).mp hj).1.subsingleton_neighborSet)
  have hCols : Set.range (fun e : ((G i).induce excludedᶜ).edgeSet => edgeSum old e.val) =
      Set.range old \ {R.least} := by
    rw [hOldEq,iso.surjective.range_comp]
    have he (e : ((G i).induce excludedᶜ).edgeSet) :
        edgeSum ((fun v : R.rows.retained => R.rows.value v.val) ∘ iso) e.val =
          edgeSum (fun v : R.rows.retained => R.rows.value v.val) (iso.mapEdgeSet e).val :=
      edgeSum_comp _ _ _
    rw [show (fun e : ((G i).induce excludedᶜ).edgeSet =>
      edgeSum ((fun v : R.rows.retained => R.rows.value v.val) ∘ iso) e.val) =
        (fun e : ((G i).induce R.rows.retained).edgeSet =>
          edgeSum (fun v : R.rows.retained => R.rows.value v.val) e.val) ∘ iso.mapEdgeSet from funext he,
      iso.mapEdgeSet.surjective.range_comp]
    exact hBal
  have hZCount : zeros.ncard = q L.root := (Set.ncard_coe_finset _).trans (R.unused_card _)
  have hHoles' : R.upper-R.least+1-((Set.range old).ncard : ℤ)+((L.B:ℤ)-1)*
      ((q L.positive-reservedPos L.B (L.negativeQuotas q) : ℕ):ℤ) ≤ (zeros.ncard:ℤ) := by
    rw [hZCount]
    have hh := R.span
    push_cast at hHoles hh
    linarith [show (0:ℤ) ≤ (Set.range old).ncard by positivity]
  letI : NeZero (n i) := ⟨fun h => (p.hubs i L.root).isLt.not_ge (by omega)⟩
  refine rainbow_of_reservoir_exclusions (by simp) hSub hub
    (fun v => ((R.unused_spec L.root v.val).mp v.property).1)
    hGraph old R.rows.root_value (hInj.comp iso.injective) (hTree.2.2.2.1.comp_iso iso)
    (fun v => R.range _ (R.rows.value_mem_rows (not_not.mp v.property))) hCols
    toParent hLeaf keys hKeys hCover L.stepB_pos _ (L.quotas_bounds q).1 hDraw hSum hHoles'

end OrdinaryIntegerTable

theorem eventually_rainbow_of_ordinary_tables
    (hn : Tendsto n atTop atTop) (hTree : ∀ i, (G i).IsTree)
    (L : MultiHubLabels p.limit) {C K : ℕ}
    (hTables : ∀ᶠ i in atTop, Nonempty (p.OrdinaryIntegerTable i (hTree i) L C K)) :
    ∀ᶠ i in atTop, ∃ label : Fin (n i) → ZMod (n i), IsRainbowBijection (G i) label := by
  classical
  let used i j := if h : Nonempty (p.OrdinaryIntegerTable i (hTree i) L C K)
    then (Classical.choice h).drawn j else 0
  have hCount : ∀ᶠ i in atTop, ∀ j, used i j ≤ K*(p.offHubVertices i).card :=
    hTables.mono (fun i hi j => by simpa [used,hi,OrdinaryIntegerTable.drawn] using (Classical.choice hi).draw j)
  have hAvail : ∀ᶠ i in atTop, ∀ j, used i j ≤ leafNeighbourCount (G i) (p.hubs i j) :=
    hTables.mono (fun i hi j => by simpa [used,hi] using (Classical.choice hi).drawn_le j)
  filter_upwards [L.eventually_profile_quota_margin p hn used (C := C) hCount hAvail,
    p.eventually_hubs_in_skeleton hn,hTables] with i hi hHub hNonempty
  exact (Classical.choice hNonempty).finish hHub (by simpa [used,hNonempty] using hi.1)
    (by simpa [used,hNonempty] using hi.2)

end HarmoniousTrees.Compact.HubProfile
