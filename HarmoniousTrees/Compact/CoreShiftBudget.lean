module

public import HarmoniousTrees.BoundedResidualInput

@[expose] public section

/-! Route allocation changes the direct-leaf shift total by only a bounded amount. -/

namespace HarmoniousTrees.Compact

open scoped BigOperators

variable {V : Type*} [Finite V] {G : SimpleGraph V}

noncomputable def fullCoreShift (G : SimpleGraph V) (label : skeletonVertices G → ℤ) : ℤ := by
  classical
  let : Fintype (skeletonVertices G) := Fintype.ofFinite _
  exact ∑ c : skeletonVertices G, label c * leafNeighbourCount G c.val

theorem core_shift_budget (hG : G.Connected) (g : skeletonVertices G)
    {r : ℕ} (chosen : Fin r ↪ V)
    (hChosen : ∀ i, chosen i ∉ skeletonVertices G ∧ chosen i ∉ leafNeighbours G g.val)
    (label : skeletonVertices G → ℤ) (hZero : label g = 0) {B : ℤ}
    (hB : 0 ≤ B) (hMagnitude : ∀ c, |label c| ≤ B)
    (shifts : residualLeaves (leafNeighbours G g.val) (skeletonVertices G ∪ Set.range chosen) → ℤ)
    (hShifts : ∀ w, ∃ c : skeletonVertices G, IsLeafAt G w.val.val c.val ∧ shifts w = label c) :
    ∃ keys : List (residualLeaves (leafNeighbours G g.val) (skeletonVertices G ∪ Set.range chosen)),
      keys.Nodup ∧ (∀ w, w ∈ keys) ∧
      |fullCoreShift G label - (keys.map shifts).sum| ≤ B * (r : ℤ) := by
  classical
  let : Fintype V := Fintype.ofFinite _
  let : Fintype (skeletonVertices G) := Fintype.ofFinite _
  let pending := residualLeaves (leafNeighbours G g.val) (skeletonVertices G ∪ Set.range chosen)
  let : Fintype pending := Fintype.ofFinite _
  let keys := (Finset.univ : Finset pending).toList
  have hExists (w : V) : ∃ c : skeletonVertices G, w ∉ skeletonVertices G → IsLeafAt G w c.val := by
    by_cases hw : w ∈ skeletonVertices G
    · exact ⟨g,fun h => (h hw).elim⟩
    · obtain ⟨c,hc,h⟩ := outside_skeleton_leaf_at_skeleton hG g.property hw
      exact ⟨⟨c,hc⟩,fun _ => h⟩
  choose owner hOwner using hExists
  let all : Finset V := Finset.univ.filter (fun w => w ∉ skeletonVertices G)
  let removed := (Finset.univ : Finset (Fin r)).map chosen
  let zero := directLeavesFinset G g.val
  let incl : pending ↪ V := ⟨fun w => w.val.val, fun _ _ h => Subtype.ext (Subtype.ext h)⟩
  let carrier := (Finset.univ : Finset pending).map incl
  let val (w : V) := label (owner w)
  have hAll (c : skeletonVertices G) :
      all.filter (fun w => owner w = c) = directLeavesFinset G c.val := by
    ext w
    rw [Finset.mem_filter,mem_directLeavesFinset]
    constructor
    · rintro ⟨hw,rfl⟩
      exact hOwner w (Finset.mem_filter.mp hw).2
    · intro hw
      have hOut := leaf_outside_skeleton hw
      exact ⟨Finset.mem_filter.mpr ⟨Finset.mem_univ _,hOut⟩,Subtype.ext (hw.2 _ (hOwner w hOut).1)⟩
  have hTotal : fullCoreShift G label = ∑ w ∈ all, val w := by
    change (∑ c : skeletonVertices G, label c * leafNeighbourCount G c.val) = _
    calc
      _ = ∑ c : skeletonVertices G, ∑ w ∈ all, if owner w = c then label c else 0 := by
        apply Finset.sum_congr rfl
        intro c _
        rw [← Finset.sum_filter,hAll,Finset.sum_const,nsmul_eq_mul,directLeavesFinset_card]
        ac_rfl
      _ = ∑ w ∈ all, ∑ c : skeletonVertices G, if owner w = c then label c else 0 := Finset.sum_comm
      _ = _ := by simp [val,eq_comm]
  have hOldZero : ∀ w ∈ zero, val w = 0 := by
    intro w hw
    have hLeaf : IsLeafAt G w g.val := mem_directLeavesFinset.mp hw
    have he : owner w = g := Subtype.ext (hLeaf.2 _ (hOwner w (leaf_outside_skeleton hLeaf)).1)
    change label (owner w) = 0
    rw [he,hZero]
  have hCarrierOut {w} (hw : w ∈ carrier) : w ∉ skeletonVertices G ∪ Set.range chosen := by
    obtain ⟨t,_,rfl⟩ := Finset.mem_map.mp hw
    exact t.property
  have hCarrierNoZero {w} (hw : w ∈ carrier) : w ∉ leafNeighbours G g.val := by
    obtain ⟨t,_,rfl⟩ := Finset.mem_map.mp hw
    exact t.val.property
  have hDisj₁ : Disjoint carrier removed := by
    apply Finset.disjoint_left.mpr
    intro w hc hr
    obtain ⟨i,_,hi⟩ := Finset.mem_map.mp hr
    exact hCarrierOut hc (Or.inr ⟨i,hi⟩)
  have hDisj₂ : Disjoint (carrier ∪ removed) zero := by
    apply Finset.disjoint_left.mpr
    intro w hcz hz
    have hz' : IsLeafAt G w g.val := mem_directLeavesFinset.mp hz
    rcases Finset.mem_union.mp hcz with hc | hr
    · exact hCarrierNoZero hc hz'
    · obtain ⟨i,_,rfl⟩ := Finset.mem_map.mp hr
      exact (hChosen i).2 hz'
  have hPartition : all = (carrier ∪ removed) ∪ zero := by
    ext w
    constructor
    · intro h
      by_cases hAtZero : IsLeafAt G w g.val
      · exact Finset.mem_union_right _ (mem_directLeavesFinset.mpr hAtZero)
      by_cases hChosenW : w ∈ Set.range chosen
      · obtain ⟨i,hi⟩ := hChosenW
        exact Finset.mem_union_left _ (Finset.mem_union_right _ (Finset.mem_map.mpr ⟨i,Finset.mem_univ _,hi⟩))
      have hOld := (Finset.mem_filter.mp h).2
      let t : pending := ⟨⟨w,hAtZero⟩,fun h => h.elim hOld hChosenW⟩
      exact Finset.mem_union_left _ (Finset.mem_union_left _ (Finset.mem_map.mpr ⟨t,Finset.mem_univ _,rfl⟩))
    · intro h
      refine Finset.mem_filter.mpr ⟨Finset.mem_univ _,?_⟩
      rcases Finset.mem_union.mp h with h | h
      · rcases Finset.mem_union.mp h with hc | hr
        · exact fun hc' => hCarrierOut hc (Or.inl hc')
        · obtain ⟨i,_,rfl⟩ := Finset.mem_map.mp hr
          exact (hChosen i).1
      · exact leaf_outside_skeleton (mem_directLeavesFinset.mp h)
  have hCarrier : ∑ w ∈ carrier, val w = (keys.map shifts).sum := by
    simp only [carrier,Finset.sum_map,keys,Finset.sum_map_toList]
    apply Finset.sum_congr rfl
    intro w _
    obtain ⟨c,hc,he⟩ := hShifts w
    have hen : IsLeafAt G w.val.val (owner w.val.val).val :=
      hOwner w.val.val (fun h => w.property (Or.inl h))
    have e : owner w.val.val = c := Subtype.ext (hc.2 _ hen.1)
    change val (incl w) = shifts w
    change label (owner w.val.val) = shifts w
    rw [e,he]
  have hDifference : fullCoreShift G label - (keys.map shifts).sum = ∑ w ∈ removed, val w := by
    have hSumZero : ∑ w ∈ zero, val w = 0 := Finset.sum_eq_zero hOldZero
    rw [hTotal,hPartition,Finset.sum_union hDisj₂,Finset.sum_union hDisj₁,hSumZero,add_zero,hCarrier]
    ring
  have hBound : |∑ w ∈ removed, val w| ≤ B * (r : ℤ) := calc
    _ ≤ ∑ w ∈ removed, |val w| := Finset.abs_sum_le_sum_abs _ _
    _ ≤ ∑ _w ∈ removed, B := Finset.sum_le_sum (fun w _ => hMagnitude (owner w))
    _ = _ := by simp [removed,mul_comm]
  exact ⟨keys,Finset.nodup_toList _,fun w => Finset.mem_toList.mpr (Finset.mem_univ w),
    by rwa [hDifference]⟩

end HarmoniousTrees.Compact
