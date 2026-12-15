module

public import HarmoniousTrees.Compact.TrunkGeometry
public import HarmoniousTrees.Compact.SideGeometry
public import HarmoniousTrees.Compact.PathRepairTask

@[expose] public section

/-! A selected interval has exactly one trunk child at every internal
position. Its other children and their side forests remain in the same
bounded hull. -/

namespace HarmoniousTrees.Compact.ParentDepth

variable {V : Type*} [Fintype V] [DecidableEq V] (P : ParentDepth V)
  {core : Set V} [Fintype core] (hRoot : P.root ∈ core)
  (hClosed : ∀ v ∈ core, P.parent v ∈ core) {D H : Finset core}
  (hSplit : (P.restrict core hRoot hClosed).root ∈ (P.restrict core hRoot hClosed).splitVertices D H)
  (hD₀ : (P.restrict core hRoot hClosed).root ∈ D)
  (hD : ∀ v ∈ D, 0 < (P.restrict core hRoot hClosed).depth v →
    (P.restrict core hRoot hClosed).parent v ∈ D)
  {s : core × ℕ} (hs : s ∈ (P.restrict core hRoot hClosed).pathPlaces hSplit)

include hSplit hD hs in
theorem fullWindow_subset_trunk : P.fullWindow hRoot hClosed s ⊆ D.image Subtype.val := by
  intro v hv
  let Q := P.restrict core hRoot hClosed
  obtain ⟨w,hw,rfl⟩ := Finset.mem_image.mp hv
  exact Finset.mem_image_of_mem Subtype.val
    (Finset.mem_of_mem_erase (Q.run_subset hSplit hD (Finset.mem_filter.mp (Finset.mem_filter.mp hs).2.1).1
      (Q.place_mem_run hSplit hs hw)))

theorem windowSites_eq_fullWindow :
    (P.fullPathPlace hRoot hClosed hSplit hs).windowSites = P.fullWindow hRoot hClosed s := by
  let Q := P.restrict core hRoot hClosed
  ext v
  constructor
  · intro hv
    obtain ⟨j,_,rfl⟩ := Finset.mem_image.mp hv
    exact P.fullPathPlace_mem hRoot hClosed hSplit hs j
  · intro hv
    obtain ⟨w,hw,rfl⟩ := Finset.mem_image.mp hv
    obtain ⟨j,he⟩ := List.mem_ofFn.mp (Q.orderedPlace_mem.mpr hw)
    have hh : (Q.concretePlace hSplit hs).vertex j = w := he
    exact Finset.mem_image.mpr ⟨j,Finset.mem_univ _,congrArg Subtype.val hh⟩

theorem fullPath_ne_root (j : ℕ) :
    (P.fullPathPlace hRoot hClosed hSplit hs).atPos j ≠ P.root := by
  intro he
  let Q := P.restrict core hRoot hClosed
  let k : Fin 25 := ⟨j % 25,Nat.mod_lt _ (by decide)⟩
  have hv : (Q.concretePlace hSplit hs).vertex k ∈ Q.placeVertices s :=
    Q.orderedPlace_mem.mp (List.mem_ofFn.mpr ⟨k,rfl⟩)
  have hRootValue : (Q.concretePlace hSplit hs).vertex k = Q.root := Subtype.ext he
  exact Finset.disjoint_left.mp (Q.place_avoids_split hSplit hs) hv (hRootValue.symm ▸ hSplit)

include hD in
theorem fullPath_unique_trunk_child {j : ℕ} (hj : j+1 < 25) {v : V}
    (hv : v ∈ D.image Subtype.val) (hv₀ : v ≠ P.root)
    (hParent : P.parent v = (P.fullPathPlace hRoot hClosed hSplit hs).atPos j) :
    v = (P.fullPathPlace hRoot hClosed hSplit hs).atPos (j+1) := by
  let Q := P.restrict core hRoot hClosed
  let p := P.fullPathPlace hRoot hClosed hSplit hs
  let c := Q.concretePlace hSplit hs
  let x := c.atPos j
  let y := c.atPos (j+1)
  obtain ⟨w,hw,rfl⟩ := Finset.mem_image.mp hv
  have hx : x ∈ Q.placeVertices s :=
    Q.orderedPlace_mem.mp (List.mem_ofFn.mpr ⟨_,rfl⟩)
  have hy : y ∈ Q.placeVertices s :=
    Q.orderedPlace_mem.mp (List.mem_ofFn.mpr ⟨_,rfl⟩)
  have hSub := Q.run_subset hSplit hD (Finset.mem_filter.mp (Finset.mem_filter.mp hs).2.1).1
  have hxD := Finset.mem_of_mem_erase (hSub (Q.place_mem_run hSplit hs hx))
  have hyD := Finset.mem_of_mem_erase (hSub (Q.place_mem_run hSplit hs hy))
  have hX : x ∉ Q.splitVertices D H := fun h =>
    Finset.disjoint_left.mp (Q.place_avoids_split hSplit hs) hx h
  have hY : y ≠ Q.root := fun h => Finset.disjoint_left.mp (Q.place_avoids_split hSplit hs) hy (h.symm ▸ hSplit)
  have hC : (Q.trunkChildren D x).card = 1 := Q.single_trunk_child_of_not_split hxD hX
  have hW' : w ∈ Q.trunkChildren D x := Finset.mem_filter.mpr
    ⟨Finset.mem_erase.mpr ⟨fun h => hv₀ (congrArg Subtype.val h),hw⟩,Subtype.ext hParent⟩
  have hY' : y ∈ Q.trunkChildren D x := Finset.mem_filter.mpr
    ⟨Finset.mem_erase.mpr ⟨hY,hyD⟩,c.adjacent_positions hj⟩
  have he := Finset.card_le_one.mp hC.le w hW' y hY'
  exact congrArg Subtype.val he

include hD in
theorem fullPath_children_in_hull {j : ℕ} (hj : j+1 < 25)
    (hRootPar : P.parent P.root = P.root)
    {v : V} (hv : P.parent v = (P.fullPathPlace hRoot hClosed hSplit hs).atPos j) :
    v ∈ P.sideHull (D := D.image Subtype.val) (Finset.mem_image_of_mem Subtype.val hD₀)
      (P.fullWindow hRoot hClosed s) := by
  let main := D.image Subtype.val
  have hm : P.root ∈ main := Finset.mem_image_of_mem Subtype.val hD₀
  let p := P.fullPathPlace hRoot hClosed hSplit hs
  have hW (k : ℕ) : p.atPos k ∈ P.fullWindow hRoot hClosed s := by
    rw [← P.windowSites_eq_fullWindow hRoot hClosed hSplit hs]
    exact p.atPos_mem _
  have hParIn : P.parent v ∈ main := by
    rw [hv]
    exact P.fullWindow_subset_trunk hRoot hClosed hSplit hD hs (hW j)
  have hNe : v ≠ P.root := by
    intro he
    rw [he,hRootPar] at hv
    exact P.fullPath_ne_root hRoot hClosed hSplit hs j hv.symm
  apply Finset.mem_filter.mpr
  refine ⟨Finset.mem_univ _,?_⟩
  by_cases h : v ∈ main
  · rw [P.anchor_fixed hm h,P.fullPath_unique_trunk_child hRoot hClosed hSplit hD hs hj h hNe hv]
    exact hW _
  · rw [← P.anchor_parent hm h,P.anchor_fixed hm hParIn,hv]
    exact hW _

end HarmoniousTrees.Compact.ParentDepth
