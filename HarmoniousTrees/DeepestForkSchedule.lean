module

public import HarmoniousTrees.DeepestForkPartition
public import HarmoniousTrees.PathForests

@[expose] public section

/-!
The side forests along the distinguished path and the two descendant
subtrees supply the input schedules for the deepest-fork construction.
-/

namespace HarmoniousTrees.RootedOrientation

open RootedChains Relation

variable {V : Type*} {G : SimpleGraph V} {g : V} {O : RootedOrientation G g} {b : O.Branch}

namespace ParentRegion.Indexed

variable {R : O.ParentRegion b} {n : ℕ}

def coefficientRows (C : R.Indexed n) : List Coeff :=
  RootedChains.root :: labels plus start C.shifts

@[simp] theorem coefficientRows_length (C : R.Indexed n) : C.coefficientRows.length = n + 1 := by
  simp [coefficientRows]

def coeffAt (C : R.Indexed n) (i : Fin (n + 1)) : Coeff :=
  C.coefficientRows[i.val]?.getD RootedChains.root

@[simp] theorem coeffAt_root (C : R.Indexed n) : C.coeffAt 0 = RootedChains.root := rfl

theorem coefficients_in_order (C : R.Indexed n) : List.ofFn C.coeffAt = C.coefficientRows := by
  apply List.ext_getElem
  · simp
  · intro i hL hR
    rw [List.getElem_ofFn]
    simp [coeffAt, List.getElem?_eq_getElem hR]

theorem properCoefficients_in_order (C : R.Indexed n) :
    List.ofFn (fun i : Fin n => C.coeffAt i.succ) = labels plus start C.shifts := by
  have h := C.coefficients_in_order
  rw [List.ofFn_succ, C.coeffAt_root, coefficientRows] at h
  exact List.cons.inj h |>.2

theorem shifts_in_order (C : R.Indexed n) :
    List.ofFn (fun i => C.coeffAt (C.parentIndex i)) = C.shifts := by
  have h := scheduleShifts_eq_final_lookup (prior := [RootedChains.root])
    (input := start) (parents := C.indices) C.indices_valid
  change C.shifts = C.indices.map (fun i => C.coefficientRows[i]?.getD RootedChains.root) at h
  rw [h]
  simp only [indices, List.map_ofFn, coeffAt, Function.comp_def]

theorem properColours_in_order (C : R.Indexed n) :
    colours plus start C.shifts = List.ofFn
      (fun i => plus (C.coeffAt i.succ) (C.coeffAt (C.parentIndex i))) := by
  have h := scheduled_colours_eq_edge_sums
    (prior := [RootedChains.root]) (input := start) (parents := C.indices) C.indices_valid
  change colours plus start C.shifts = (labels plus start C.shifts).zipWith plus
    (C.indices.map fun i => C.coefficientRows[i]?.getD RootedChains.root) at h
  rw [h]
  apply List.ext_getElem
  · simp [indices]
  · intro i hL hR
    have hi : i < n := by simpa using hR
    rw [← Option.some_inj, ← List.getElem?_eq_getElem, ← List.getElem?_eq_getElem,
      List.getElem?_zipWith, List.getElem?_map]
    simp [indices, hi, coeffAt, coefficientRows]

theorem size_positive_of_mem_ne_center (C : R.Indexed n) (w : R.Vertex)
    (hNe : w ≠ R.rootVertex) : 0 < n := by
  obtain ⟨i, rfl⟩ := C.vertex.surjective w
  have hIndex : i ≠ 0 := fun h => hNe (h ▸ C.first)
  have hPositive : 0 < i.val := by
    by_contra h
    apply hIndex
    apply Fin.ext
    have : i.val = 0 := by omega
    exact this
  have hi := i.isLt
  omega

theorem nonempty_shifts_of_mem_ne_center (C : R.Indexed n) (w : R.Vertex)
    (hne : w ≠ R.rootVertex) : C.shifts ≠ [] := by
  have h := C.size_positive_of_mem_ne_center w hne
  intro he
  have := C.shifts_length
  simp [he] at this
  omega

end ParentRegion.Indexed

namespace DeepestForkChart

structure Schedules (D : O.DeepestForkChart b) where
  sideCount : Fin (D.path.length + 1) → ℕ
  side : ∀ i, (D.sideRegion i).Indexed (sideCount i)
  zCount : ℕ
  belowZ : (O.descendantRegion D.z).Indexed zCount
  vCount : ℕ
  belowV : (O.descendantRegion D.v).Indexed vCount
  residual : List (O.BranchVertex b)
  residualNodup : residual.Nodup
  residualMem : ∀ w, w ∈ residual ↔ D.ResidualLeaf w

noncomputable def schedules [Finite V] (D : O.DeepestForkChart b) : D.Schedules := by
  classical
  let : Fintype (O.BranchVertex b) := Fintype.ofFinite _
  let family (i : Fin (D.path.length + 1)) := ParentRegion.exists_indexed (D.sideRegion i)
  let zSchedules := ParentRegion.exists_indexed (O.descendantRegion D.z)
  let vSchedules := ParentRegion.exists_indexed (O.descendantRegion D.v)
  let R := Finset.univ.filter D.ResidualLeaf
  refine ⟨fun i => (family i).choose, fun i => (family i).choose_spec.some,
    zSchedules.choose, zSchedules.choose_spec.some, vSchedules.choose, vSchedules.choose_spec.some,
    R.toList, Finset.nodup_toList R, ?_⟩
  intro w
  simp [R]

namespace Schedules

variable {D : O.DeepestForkChart b}

noncomputable def earlierSideShifts (S : D.Schedules) : List (List Coeff) :=
  List.ofFn fun i : Fin D.path.length => (S.side i.castSucc).shifts

noncomputable def terminalSideShifts (S : D.Schedules) : List Coeff :=
  (S.side (Fin.last D.path.length)).shifts

noncomputable def retainedShifts (S : D.Schedules) : List Coeff :=
  pathForestShifts RootedChains.root start S.terminalSideShifts S.earlierSideShifts

noncomputable def pCoefficient (S : D.Schedules) : Coeff :=
  pathForestParent RootedChains.root start S.earlierSideShifts

theorem retained_earlier (S : D.Schedules) :
    EarlierParents [RootedChains.root] start S.retainedShifts := by
  apply pathForest_earlier _ _ _ _ _ List.mem_cons_self
    (S.side (Fin.last D.path.length)).shifts_earlier
  intro shifts hm
  obtain ⟨i, rfl⟩ := List.mem_ofFn.mp hm
  exact (S.side i.castSucc).shifts_earlier

theorem p_mem (S : D.Schedules) :
    S.pCoefficient ∈ RootedChains.root :: labels plus start S.retainedShifts :=
  pathForest_parent_mem _ _ _ _

theorem p_independent (S : D.Schedules) :
    det (asLinear (output plus start S.retainedShifts)) (asLinear S.pCoefficient) ≠ 0 := by
  have h := pathForest_det_ne RootedChains.root start S.terminalSideShifts S.earlierSideShifts
    (by decide)
  intro he
  apply h
  change det (asLinear S.pCoefficient) (asLinear (output plus start S.retainedShifts)) = 0
  unfold det at he ⊢
  have h₁ := Int.sub_eq_zero.mp he
  exact Int.sub_eq_zero.mpr (by simpa only [Int.mul_comm] using h₁.symm)

noncomputable def sideVertices (S : D.Schedules) (i : Fin (D.path.length + 1)) :
    List (O.BranchVertex b) :=
  List.ofFn (fun j => ((S.side i).vertex j).val)

theorem sideVertices_mem (S : D.Schedules) (i : Fin (D.path.length + 1)) (v : O.BranchVertex b) :
    v ∈ S.sideVertices i ↔ v = D.path.vertex i ∨ D.Side i v := by
  rw [sideVertices, List.mem_ofFn]
  constructor
  · rintro ⟨j, rfl⟩
    exact ((S.side i).vertex j).property
  · intro hv
    obtain ⟨j, hj⟩ := (S.side i).vertex.surjective ⟨v, hv⟩
    exact ⟨j, congrArg Subtype.val hj⟩

theorem sideVertices_attach (S : D.Schedules) {i : Fin (D.path.length + 1)} {v : O.BranchVertex b}
    (hv : v ∈ S.sideVertices i) : D.path.attachment v = i := by
  rcases (S.sideVertices_mem i v).mp hv with rfl | hSide
  · exact D.path.attachment_self i
  · exact hSide.2.1

noncomputable def retainedVertices (S : D.Schedules) : List (O.BranchVertex b) :=
  (List.ofFn S.sideVertices).flatten

theorem retainedVertices_mem (S : D.Schedules) (v : O.BranchVertex b) :
    v ∈ S.retainedVertices ↔ D.Retained v := by
  rw [retainedVertices, List.mem_flatten]
  constructor
  · rintro ⟨batch, hBatch, hm⟩
    obtain ⟨i, rfl⟩ := List.mem_ofFn.mp hBatch
    rcases (S.sideVertices_mem i v).mp hm with rfl | hSide
    · exact D.path_retained i
    · exact hSide.1
  · intro hv
    obtain ⟨i, hi⟩ := D.retained_path_partition hv
    exact ⟨_, List.mem_ofFn.mpr ⟨i, rfl⟩, (S.sideVertices_mem i v).mpr (hi.elim
      (fun he => Or.inl he.symm) Or.inr)⟩

theorem retainedVertices_nodup (S : D.Schedules) : S.retainedVertices.Nodup := by
  rw [retainedVertices, List.nodup_flatten]
  refine ⟨?_, ?_⟩
  · intro l hl
    obtain ⟨i, rfl⟩ := List.mem_ofFn.mp hl
    apply List.nodup_ofFn.mpr
    intro j k he
    exact (S.side i).vertex.injective (Subtype.ext he)
  · rw [List.pairwise_iff_getElem]
    intro i j hi hj hLt
    rw [List.getElem_ofFn, List.getElem_ofFn]
    apply List.disjoint_left.mpr
    intro w hw₁ hw₂
    have h₁ := S.sideVertices_attach hw₁
    have h₂ := S.sideVertices_attach hw₂
    have he := congrArg Fin.val (h₁.symm.trans h₂)
    change i = j at he
    omega

theorem v_shifts_ne_nil (S : D.Schedules) : S.belowV.shifts ≠ [] := by
  obtain ⟨w, hw⟩ := D.vInternal
  let u : O.BranchVertex b := ⟨w, O.child_branch_of D.v hw⟩
  have hChild : O.ChildOf u D.v := hw
  let q : (O.descendantRegion D.v).Vertex := ⟨u, ReflTransGen.single hChild⟩
  apply S.belowV.nonempty_shifts_of_mem_ne_center q
  intro he
  have hEq : u = D.v := congrArg Subtype.val he
  have hRank := childOf_rank hChild
  rw [hEq] at hRank
  omega

/-- The actual retained, z-subtree, v-subtree and residual regions provide
the chain and determinant hypotheses of the deepest-fork calculation. -/
theorem deepestFork_schedule_certificate (S : D.Schedules) {c : O.Branch} {n : ℕ}
    (C : O.IndexedBranch c n) (hn : 0 < n) :
    ∃ base : ℤ,
      let as := S.retainedShifts
      let zs := S.belowZ.shifts
      let vs := S.belowV.shifts
      let cs := C.shifts
      let k := S.residual.length
      let p := S.pCoefficient
      let vertices := 0 :: (forkForms as zs vs cs p k).map (evaluateFork base)
      let input := evaluateFork base (forkScale (output plus start cs).2 (oldLift start))
      vertices.Nodup ∧ (input :: deepestForkColours base as zs vs cs p k).Perm vertices := by
  obtain ⟨vFirst, vRest, hVList⟩ := List.exists_cons_of_ne_nil S.v_shifts_ne_nil
  have hCNe : C.shifts ≠ [] := by
    intro he
    have hSize := C.shifts_length
    simp [he] at hSize
    omega
  obtain ⟨cFirst, cRest, hCList⟩ := List.exists_cons_of_ne_nil hCNe
  have hV : EarlierParents [RootedChains.root] start (vFirst :: vRest) :=
    hVList ▸ S.belowV.shifts_earlier
  have hC : EarlierParents [RootedChains.root] start (cFirst :: cRest) :=
    hCList ▸ C.shifts_earlier
  simpa only [← hVList, ← hCList] using two_rooted_branches_deepest_fork
    S.retainedShifts S.belowZ.shifts vFirst vRest cFirst cRest S.pCoefficient S.residual.length
    S.retained_earlier S.belowZ.shifts_earlier hV hC S.p_mem S.p_independent

end Schedules

end DeepestForkChart

end HarmoniousTrees.RootedOrientation
