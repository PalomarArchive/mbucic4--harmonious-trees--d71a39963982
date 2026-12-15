module

public import HarmoniousTrees.Compact.PreparedFree
public import HarmoniousTrees.Compact.HeldForestOrder

@[expose] public section

/-! The free positive rows of a prepared branch determine its whole
remaining parent-ordered forest. -/

namespace HarmoniousTrees.Compact.FreePacket

variable {V : Type*} [Fintype V] [DecidableEq V] {parent : V → V} {root : V}
  {base : PartialRows parent root} (F : FreePacket base)
  {T : SimpleGraph V} (O : RootedOrientation T root) (depth : ParentDepth V)

theorem prepare_held_branch_data (hParent : depth.parent = parent) (hRoot : depth.root = root)
    (hActual : ∀ v : {v : V // v ≠ root}, parent v.val = O.parent v)
    (hTemp : F.temporary = ∅) (hFreshSpare : F.spare ∉ base.used) :
    ∃ P : PreparedClosing base,
      P.negative = [] ∧ P.restore = ∅ ∧
      P.group.seeds = F.seedRows ∧ P.group.seeds.length+P.group.shifts.length = P.keys.card ∧
      (∀ v, v ∈ P.keys ↔ v ∈ depth.heldRegion base.used.toFinset (F.rows.map Prod.fst).toFinset) := by
  classical
  let seeds := F.rows.map Prod.fst
  let fixed := base.used.toFinset
  have hRootFixed : root ∈ fixed := List.mem_toFinset.mpr base.root_used
  obtain ⟨order,⟨schedule⟩,hDistinct,hOrder⟩ := depth.exists_held_forest_order O fixed seeds hRootFixed
    (fun v => hParent.symm ▸ hActual v)
  have hNonempty : order ≠ [] := by
    have hHead : F.head ∈ seeds := List.mem_map_of_mem F.head_row
    have hHeadFresh : F.head ∉ fixed := fun h => F.fresh _ hHead (List.mem_toFinset.mp h)
    have hHeld : F.head ∈ depth.heldRegion fixed seeds.toFinset :=
      depth.held_not_fixed_start (List.mem_toFinset.mpr hHead) hHeadFresh
    have hSNe : F.spare ≠ depth.root := fun he => hFreshSpare ((he.trans hRoot).symm ▸ base.root_used)
    have hd : 0 < depth.depth F.spare :=
      Nat.pos_of_ne_zero (fun h => hSNe (depth.eq_root _ h))
    have hPar : depth.parent F.spare = F.head := hParent.symm ▸ F.spare_parent
    have hSpare : F.spare ∈ depth.heldRegion fixed seeds.toFinset :=
      depth.parent_held_of_not_fixed (fun h => hFreshSpare (List.mem_toFinset.mp h)) hd (hPar.symm ▸ hHeld)
    have hMem := (hOrder F.spare).mpr ⟨hSpare,F.spare_unused⟩
    intro he
    simp [he] at hMem
  have hDisjoint : (order.map Subtype.val).Disjoint seeds := by
    intro v hv hs
    exact ((hOrder v).mp hv).2 hs
  let P := F.prepareClosing schedule hNonempty hActual hTemp hDistinct hDisjoint
  refine ⟨P,rfl,rfl,rfl,?_,?_⟩
  · have hn : (seeds ++ order.map Subtype.val).Nodup :=
      List.nodup_append.mpr ⟨F.keys_nodup,hDistinct,fun _ ha _ hb he => hDisjoint hb (he ▸ ha)⟩
    change F.seedRows.length+(rawShifts F.seedRows rawStart schedule.parents).length =
      (seeds ++ order.map Subtype.val).toFinset.card
    rw [F.seedRows_length,rawShifts_length,List.toFinset_card_of_nodup hn,List.length_append,
      List.length_map]
    simp [seeds,RootedOrientation.BoundaryOrderedForest.parents]
  intro v
  change v ∈ (seeds ++ order.map Subtype.val).toFinset ↔
    v ∈ depth.heldRegion fixed seeds.toFinset
  rw [List.mem_toFinset,List.mem_append,hOrder]
  constructor
  · rintro (hs|⟨hh,_⟩)
    · exact depth.held_not_fixed_start (List.mem_toFinset.mpr hs)
        (fun h => F.fresh v hs (List.mem_toFinset.mp h))
    · exact hh
  · intro hv
    exact (em (v ∈ seeds)).imp id (fun hn => ⟨hv,hn⟩)

theorem prepare_held_branch (hParent : depth.parent = parent) (hRoot : depth.root = root)
    (hActual : ∀ v : {v : V // v ≠ root}, parent v.val = O.parent v)
    (hTemp : F.temporary = ∅) (hFreshSpare : F.spare ∉ base.used) :
    ∃ P : PreparedClosing base,
      P.negative = [] ∧ P.restore = ∅ ∧
      (∀ v, v ∈ P.keys ↔ v ∈ depth.heldRegion base.used.toFinset (F.rows.map Prod.fst).toFinset) := by
  obtain ⟨P,hN,hR,_,_,hK⟩ := F.prepare_held_branch_data O depth hParent hRoot hActual hTemp hFreshSpare
  exact ⟨P,hN,hR,hK⟩

end HarmoniousTrees.Compact.FreePacket
