module

public import HarmoniousTrees.Compact.TrunkRuns
public import HarmoniousTrees.Compact.PathPlaces

@[expose] public section

/-! Turn the numerical place budget into disjoint paths in the trunk. -/

namespace HarmoniousTrees.Compact.ParentDepth

open scoped BigOperators

variable {V : Type*} [Fintype V] [DecidableEq V] (P : ParentDepth V)
  {D H : Finset V}

def runEnds (D H : Finset V) : Finset V :=
  (D.erase P.root).filter (fun v => v ∈ P.splitVertices D H)

noncomputable def pathPlaces (hRoot : P.root ∈ P.splitVertices D H) : Finset (V × ℕ) :=
  Finset.univ.product (Finset.range (Fintype.card V)) |>.filter (fun s =>
    s.1 ∈ P.runEnds D H ∧ s.2 < P.runLength hRoot s.1/150)

def placeVertices (s : V × ℕ) : Finset V :=
  (Finset.Icc (placeStart s.2) (placeEnd s.2)).image (fun i => P.ancestor i s.1)

theorem place_mem_run (hRoot : P.root ∈ P.splitVertices D H) {s : V × ℕ}
    (hs : s ∈ P.pathPlaces hRoot) : P.placeVertices s ⊆ P.run hRoot s.1 := by
  have hi := (Finset.mem_filter.mp hs).2.2
  have hEnd := (place_bounds hi).2.2
  intro v hv
  obtain ⟨j,hj,he⟩ := Finset.mem_image.mp hv
  exact Finset.mem_image.mpr ⟨j,Finset.mem_range.mpr (by
    have h := (Finset.mem_Icc.mp hj).2
    omega),he⟩

theorem place_has_25_vertices (hRoot : P.root ∈ P.splitVertices D H) {s : V × ℕ}
    (hs : s ∈ P.pathPlaces hRoot) : (P.placeVertices s).card = 25 := by
  have hEndPoint := (Finset.mem_filter.mp (Finset.mem_filter.mp hs).2.1).1
  have hDepth : 0 < P.depth s.1 :=
    Nat.pos_of_ne_zero (fun e => (Finset.mem_erase.mp hEndPoint).1 (P.eq_root s.1 e))
  have hBound := P.runLength_le_depth hRoot hDepth
  have hEnd := (place_bounds (Finset.mem_filter.mp hs).2.2).2.2
  rw [placeVertices,Finset.card_image_of_injOn,Nat.card_Icc]
  · have he : placeEnd s.2 = placeStart s.2+24 := rfl
    omega
  · intro i hi j hj he
    have hi' := (Finset.mem_Icc.mp hi).2
    have hj' := (Finset.mem_Icc.mp hj).2
    have h := congrArg P.depth he
    rw [P.depth_ancestor (show i ≤ P.depth s.1 by omega),
      P.depth_ancestor (show j ≤ P.depth s.1 by omega)] at h
    omega

theorem place_disjoint_of_ne (hRoot : P.root ∈ P.splitVertices D H)
    (hClosed : ∀ v ∈ D, 0 < P.depth v → P.parent v ∈ D) :
    (P.pathPlaces hRoot : Set (V × ℕ)).PairwiseDisjoint P.placeVertices := by
  rintro ⟨v,i⟩ hs ⟨w,j⟩ ht he
  by_cases hvw : v = w
  · subst w
    apply Finset.disjoint_left.mpr
    intro u hu hv
    have hEndPoint := (Finset.mem_filter.mp (Finset.mem_filter.mp hs).2.1).1
    have hDepth : 0 < P.depth v :=
      Nat.pos_of_ne_zero (fun e => (Finset.mem_erase.mp hEndPoint).1 (P.eq_root v e))
    have hBound := P.runLength_le_depth hRoot hDepth
    have hUpperI : placeEnd i+54 ≤ P.runLength hRoot v :=
      (place_bounds (Finset.mem_filter.mp hs).2.2).2.2
    have hUpperJ : placeEnd j+54 ≤ P.runLength hRoot v :=
      (place_bounds (Finset.mem_filter.mp ht).2.2).2.2
    obtain ⟨k,hk,hk'⟩ := Finset.mem_image.mp hu
    obtain ⟨l,hl,hl'⟩ := Finset.mem_image.mp hv
    have hkRange : placeStart i ≤ k ∧ k ≤ placeEnd i := Finset.mem_Icc.mp hk
    have hlRange : placeStart j ≤ l ∧ l ≤ placeEnd j := Finset.mem_Icc.mp hl
    change P.ancestor k v = u at hk'
    change P.ancestor l v = u at hl'
    have hDepthEq := congrArg P.depth (hk'.trans hl'.symm)
    rw [P.depth_ancestor (show k ≤ P.depth v by omega),
      P.depth_ancestor (show l ≤ P.depth v by omega)] at hDepthEq
    have hkl : k = l := by omega
    subst l
    have hi : i ≠ j := fun h => he (by subst j; rfl)
    rcases lt_or_gt_of_ne hi with h | h
    · have := place_gap h
      omega
    · have := place_gap h
      omega
  · have hPartition := (P.run_partition hRoot hClosed).2
    exact Disjoint.mono (P.place_mem_run hRoot hs) (P.place_mem_run hRoot ht)
      (hPartition (Finset.mem_filter.mp hs).2.1 (Finset.mem_filter.mp ht).2.1 hvw)

theorem place_avoids_split (hRoot : P.root ∈ P.splitVertices D H) {s : V × ℕ}
    (hs : s ∈ P.pathPlaces hRoot) : Disjoint (P.placeVertices s) (P.splitVertices D H) := by
  apply Finset.disjoint_left.mpr
  intro v hv hh
  obtain ⟨j,hj,rfl⟩ := Finset.mem_image.mp hv
  have hi := (Finset.mem_filter.mp hs).2.2
  have hEnd := (place_bounds hi).2.2
  have hPos := (place_bounds hi).1
  have hJ := Finset.mem_Icc.mp hj
  exact P.run_interior_not_split hRoot (by omega) (by omega) hh

theorem pathPlaces_count (hRoot : P.root ∈ P.splitVertices D H) :
    (P.pathPlaces hRoot).card =
      ∑ v ∈ P.runEnds D H, P.runLength hRoot v/150 := by
  have hFilter : (P.pathPlaces hRoot).filter (fun s => s.1 ∈ P.runEnds D H) =
      P.pathPlaces hRoot := by
    ext s
    exact Finset.mem_filter.trans (and_iff_left_of_imp fun hs => (Finset.mem_filter.mp hs).2.1)
  rw [← hFilter,← Finset.sum_card_fiberwise_eq_card_filter
    (P.pathPlaces hRoot) (P.runEnds D H) Prod.fst]
  apply Finset.sum_congr rfl
  intro v hv
  have hDepth : 0 < P.depth v := Nat.pos_of_ne_zero fun e =>
    (Finset.mem_erase.mp ((Finset.mem_filter.mp hv).1)).1 (P.eq_root v e)
  have hLen := P.runLength_le_depth hRoot hDepth
  have hMax := P.depth_lt_card v
  have hFibre :
      (P.pathPlaces hRoot).filter (fun s => s.1 = v) =
        {v} ×ˢ Finset.range (P.runLength hRoot v/150) := by
    ext ⟨w,i⟩
    simp only [pathPlaces,Finset.mem_filter,Finset.mem_product,
      Finset.mem_singleton,Finset.mem_range]
    constructor
    · rintro ⟨⟨_,_,hi⟩,rfl⟩
      exact ⟨rfl,hi⟩
    · rintro ⟨he,hi⟩
      subst w
      have hHalf := Nat.div_le_self (P.runLength hRoot v) 150
      have hiCard : i < Fintype.card V := by omega
      refine ⟨⟨?_,hv,hi⟩,rfl⟩
      exact Finset.mem_product.mpr ⟨Finset.mem_univ _,Finset.mem_range.mpr hiCard⟩
  rw [hFibre,Finset.card_product,Finset.card_singleton,Finset.card_range,one_mul]

theorem pathPlaces_cover_count (hRoot : P.root ∈ P.splitVertices D H)
    (hClosed : ∀ v ∈ D, 0 < P.depth v → P.parent v ∈ D) :
    (D.erase P.root).card ≤
      150*(P.pathPlaces hRoot).card+149*(P.runEnds D H).card := by
  have ⟨hCover,hDisjoint⟩ := P.run_partition hRoot hClosed
  change ((P.runEnds D H).biUnion (P.run hRoot)) = D.erase P.root at hCover
  change (P.runEnds D H : Set V).PairwiseDisjoint (P.run hRoot) at hDisjoint
  rw [← hCover,Finset.card_biUnion hDisjoint,P.pathPlaces_count hRoot]
  calc
    _ = ∑ v ∈ P.runEnds D H, P.runLength hRoot v := by
      apply Finset.sum_congr rfl
      intro v hv
      exact P.run_card hRoot (Nat.pos_of_ne_zero fun e =>
        (Finset.mem_erase.mp (Finset.mem_filter.mp hv).1).1 (P.eq_root v e))
    _ ≤ ∑ v ∈ P.runEnds D H, (150*(P.runLength hRoot v/150)+149) := by
      apply Finset.sum_le_sum
      intro v _
      have h := long_path_places_count [P.runLength hRoot v]
      simpa using h
    _ = _ := by rw [Finset.sum_add_distrib,Finset.mul_sum]; simp [Nat.mul_comm]

def orderedPlace (s : V × ℕ) : List V :=
  List.ofFn (fun j : Fin 25 => P.ancestor (placeEnd s.2-j.val) s.1)

@[simp] theorem orderedPlace_length (s : V × ℕ) : (P.orderedPlace s).length = 25 := by
  simp [orderedPlace]

theorem orderedPlace_chain (s : V × ℕ) :
    (P.orderedPlace s).IsChain (fun u v => P.parent v = u) := by
  rw [List.isChain_iff_getElem]
  intro i hi
  simp only [orderedPlace,List.getElem_ofFn]
  have hEnd : placeEnd s.2 = placeStart s.2+24 := rfl
  have hi' : i+1 < 25 := by simpa using hi
  have he : placeEnd s.2-(i+1)+1 = placeEnd s.2-i := by omega
  rw [← P.ancestor_succ,he]

theorem orderedPlace_mem {s : V × ℕ} {v : V} :
    v ∈ P.orderedPlace s ↔ v ∈ P.placeVertices s := by
  rw [orderedPlace,placeVertices,List.mem_ofFn,Finset.mem_image]
  have hEnd : placeEnd s.2 = placeStart s.2+24 := rfl
  constructor
  · rintro ⟨j,hj⟩
    exact ⟨placeEnd s.2-j.val,Finset.mem_Icc.mpr ⟨by have := j.isLt; omega,by omega⟩,hj⟩
  · rintro ⟨k,hk,rfl⟩
    obtain ⟨hLo,hHi⟩ := Finset.mem_Icc.mp hk
    let j : Fin 25 := ⟨placeEnd s.2-k,by omega⟩
    refine ⟨j,?_⟩
    have he : placeEnd s.2-j.val = k := by dsimp [j]; omega
    rw [he]

end HarmoniousTrees.Compact.ParentDepth
