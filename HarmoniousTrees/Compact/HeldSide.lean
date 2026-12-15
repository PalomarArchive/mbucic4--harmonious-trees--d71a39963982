module

public import HarmoniousTrees.Compact.PreparedSide
public import HarmoniousTrees.Compact.HeldForestOrder

@[expose] public section

/-! The side-path seeds hold exactly the remaining descendants up to
their already assigned successor boundaries. -/

namespace HarmoniousTrees.Compact.SidePaths.Place

open scoped Classical

variable {V : Type*} [Fintype V] [DecidableEq V] {parent : V → V} {root : V}
  {c : ℕ} (P : Place parent c)

theorem mem_newVertices_seed_or_first {v : V} :
    v ∈ P.newVertices ↔ v ∈ P.seedKeys ∨ ∃ i, P.first i = v := by
  rw [← P.row_keys 0 0 0]
  constructor
  · intro hv
    obtain ⟨r,hr,he⟩ := List.mem_map.mp hv
    rcases P.sideRows_classify 0 0 0 hr with ⟨i,rfl⟩|⟨i,j,rfl⟩
    · exact Or.inr ⟨i,he⟩
    · exact Or.inl (List.mem_map.mpr ⟨(i,j),Finset.mem_toList.mpr (Finset.mem_univ _),he⟩)
  · rintro (h|⟨i,rfl⟩)
    · obtain ⟨⟨i,j⟩,_,rfl⟩ := List.mem_map.mp h
      exact List.mem_map_of_mem (P.sideRows_child_mem 0 0 0 i j)
    · exact List.mem_map_of_mem (P.sideRows_first_mem 0 0 0 i)

variable {base : PartialRows parent root} {T : SimpleGraph V} (O : RootedOrientation T root)
  (depth : ParentDepth V)

theorem prepare_held_side_data (hParent : depth.parent = parent)
    (hActual : ∀ v : {v : V // v ≠ root}, parent v.val = O.parent v)
    (hc : 0 < c) (a b : ℤ)
    (hNonzero : ∀ i, p a b i ≠ 0)
    (hOffsets : ∀ i j, 0 < j → j ≤ c → y c a b 0 (i+1) j ≠ y c a b 0 i j)
    (hUp : ∀ i, P.upper i ∈ base.used ∧ base.value (P.upper i) = p a b i)
    (hLow : ∀ i, P.lower i ∈ base.used ∧ base.value (P.lower i) = q c a b i)
    (hLowN : P.lowerVertices.Nodup) (hKeyN : P.newVertices.Nodup)
    (hFreshSeeds : ∀ v ∈ P.seedKeys, v ∉ base.used)
    (hFirstOutside : ∀ i, P.first i ∉ depth.heldRegion base.used.toFinset P.seedKeys.toFinset)
    (hExtra : ∃ v, v ∈ depth.heldRegion base.used.toFinset P.seedKeys.toFinset ∧ v ∉ P.seedKeys) :
    ∃ Q : PreparedClosing base, Q.negative = negativeOffsets a b ∧
      Q.restore = P.lowerVertices.toFinset ∧ Q.group.seeds = seedRows c a b ∧
      Q.group.seeds.length + Q.group.shifts.length + Q.negative.length = Q.keys.card ∧
      (∀ v, v ∈ Q.keys ↔ (∃ i, P.first i = v) ∨
        v ∈ depth.heldRegion base.used.toFinset P.seedKeys.toFinset) := by
  let fixed := base.used.toFinset
  have hRootFixed : root ∈ fixed := List.mem_toFinset.mpr base.root_used
  obtain ⟨order,⟨schedule⟩,hDistinct,hOrder⟩ :=
    depth.exists_held_forest_order O fixed P.seedKeys hRootFixed (fun v => hParent.symm ▸ hActual v)
  have hNonempty : order ≠ [] := by
    obtain ⟨v,hv,hs⟩ := hExtra
    have hh := (hOrder v).mpr ⟨hv,hs⟩
    intro he
    simp [he] at hh
  have hDis : (order.map Subtype.val).Disjoint P.newVertices := by
    intro v hv hn
    obtain ⟨hm,hSeed⟩ := (hOrder v).mp hv
    rcases P.mem_newVertices_seed_or_first.mp hn with hs|⟨i,rfl⟩
    · exact hSeed hs
    · exact hFirstOutside i hm
  let Q := P.prepareClosing base hActual hc a b hNonzero hOffsets schedule hNonempty hUp hLow
    hLowN hKeyN hDistinct hDis
  refine ⟨Q,rfl,rfl,rfl,?_,?_⟩
  · have hn : (P.newVertices ++ order.map Subtype.val).Nodup :=
      List.nodup_append.mpr ⟨hKeyN,hDistinct,fun _ ha _ hb he => hDis hb (he ▸ ha)⟩
    change (seedRows c a b).length+(rawShifts (seedRows c a b) rawStart schedule.parents).length+
      (negativeOffsets a b).length = (P.newVertices ++ order.map Subtype.val).toFinset.card
    rw [rawShifts_length,List.toFinset_card_of_nodup hn,List.length_append,List.length_map]
    simp [seedRows,seedIndices,negativeOffsets,newVertices,threeLists,
      RootedOrientation.BoundaryOrderedForest.parents]
    <;> omega
  intro v
  change v ∈ (P.newVertices ++ order.map Subtype.val).toFinset ↔ _
  rw [List.mem_toFinset,List.mem_append,P.mem_newVertices_seed_or_first,hOrder]
  constructor
  · rintro ((hs|hs)|⟨hv,_⟩)
    · exact Or.inr (depth.held_not_fixed_start (List.mem_toFinset.mpr hs)
        (fun h => hFreshSeeds v hs (List.mem_toFinset.mp h)))
    · exact Or.inl hs
    · exact Or.inr hv
  · rintro (h|h)
    · exact Or.inl (Or.inr h)
    · by_cases hs : v ∈ P.seedKeys
      · exact Or.inl (Or.inl hs)
      · exact Or.inr ⟨h,hs⟩

theorem prepare_held_side (hParent : depth.parent = parent)
    (hActual : ∀ v : {v : V // v ≠ root}, parent v.val = O.parent v)
    (hc : 0 < c) (a b : ℤ)
    (hNonzero : ∀ i, p a b i ≠ 0)
    (hOffsets : ∀ i j, 0 < j → j ≤ c → y c a b 0 (i+1) j ≠ y c a b 0 i j)
    (hUp : ∀ i, P.upper i ∈ base.used ∧ base.value (P.upper i) = p a b i)
    (hLow : ∀ i, P.lower i ∈ base.used ∧ base.value (P.lower i) = q c a b i)
    (hLowN : P.lowerVertices.Nodup) (hKeyN : P.newVertices.Nodup)
    (hFreshSeeds : ∀ v ∈ P.seedKeys, v ∉ base.used)
    (hFirstOutside : ∀ i, P.first i ∉ depth.heldRegion base.used.toFinset P.seedKeys.toFinset)
    (hExtra : ∃ v, v ∈ depth.heldRegion base.used.toFinset P.seedKeys.toFinset ∧ v ∉ P.seedKeys) :
    ∃ Q : PreparedClosing base, Q.negative = negativeOffsets a b ∧
      Q.restore = P.lowerVertices.toFinset ∧
      (∀ v, v ∈ Q.keys ↔ (∃ i, P.first i = v) ∨
        v ∈ depth.heldRegion base.used.toFinset P.seedKeys.toFinset) := by
  obtain ⟨Q,hN,hR,_,_,hK⟩ := P.prepare_held_side_data O depth hParent hActual hc a b hNonzero
    hOffsets hUp hLow hLowN hKeyN hFreshSeeds hFirstOutside hExtra
  exact ⟨Q,hN,hR,hK⟩

end HarmoniousTrees.Compact.SidePaths.Place
