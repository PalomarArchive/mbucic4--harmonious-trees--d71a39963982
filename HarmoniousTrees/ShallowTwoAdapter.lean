module

public import HarmoniousTrees.RootedRowAssignment
public import HarmoniousTrees.ShallowTwoBlocks

@[expose] public section

/-! Transfer the shallow two-child schedule to the corresponding graph incidences. -/

namespace HarmoniousTrees.RootedOrientation

open RootedChains ShallowBranches

variable {W : Type*} {H : SimpleGraph W} {p : W}

structure ShallowTwoChart (O : RootedOrientation H p) where
  u : {x : W // x ≠ p}
  z : {x : W // x ≠ p}
  parent_u : O.parent u = p
  parent_z : O.parent z = u.val
  branch : O.Branch
  n : ℕ
  positive : 0 < n
  C : O.IndexedBranch branch n
  b : ℕ
  k : ℕ
  m : ℕ
  atP : Bool
  zLeaf : Fin b → {x : W // x ≠ p}
  extraLeaf : Fin k → {x : W // x ≠ p}
  pairedP : Fin m → {x : W // x ≠ p}
  pairedU : Fin m → {x : W // x ≠ p}
  parent_zLeaf : ∀ i, O.parent (zLeaf i) = z.val
  parent_extra : ∀ i, O.parent (extraLeaf i) = if atP then p else u.val
  parent_pairedP : ∀ i, O.parent (pairedP i) = p
  parent_pairedU : ∀ i, O.parent (pairedU i) = u.val

namespace ShallowTwoChart

variable {O : RootedOrientation H p} (S : O.ShallowTwoChart)

def v (i : Fin (S.n + 1)) : {x : W // x ≠ p} := (S.C.vertex i).val

theorem parent_v0 : O.parent (S.v 0) = p := by
  unfold v
  rw [S.C.first]
  exact S.branch.property

theorem parent_v (i : Fin S.n) : O.parent (S.v i.succ) = (S.v (S.C.parentIndex i)).val :=
  (S.C.parentVertex i).symm

def pairOrder : List {x : W // x ≠ p} :=
  (List.ofFn fun i => [S.pairedP i, S.pairedU i]).flatten

def vertexOrder : List {x : W // x ≠ p} :=
  S.z :: (List.ofFn S.v ++ S.u :: (List.ofFn S.zLeaf ++ List.ofFn S.extraLeaf ++ S.pairOrder))

def colourOrder : List {x : W // x ≠ p} :=
  [S.u, S.v 0, S.z] ++
    (List.ofFn S.extraLeaf ++ List.ofFn S.zLeaf ++ List.ofFn (fun i : Fin S.n => S.v i.succ) ++ S.pairOrder)

theorem mem_colourOrder_iff (x : {x : W // x ≠ p}) : x ∈ S.colourOrder ↔ x ∈ S.vertexOrder := by
  simp only [vertexOrder, colourOrder, List.ofFn_succ (f := S.v), List.cons_append, List.nil_append,
    List.mem_cons, List.mem_append]
  tauto

end ShallowTwoChart

end HarmoniousTrees.RootedOrientation

namespace HarmoniousTrees

open RootedChains RootedOrientation ShallowBranches

private theorem ofFn_rows {A : Type*} {n : ℕ} (rows : List A) (hLength : rows.length = n)
    (fallback : A) : (List.ofFn fun i : Fin n => rows[i.val]?.getD fallback) = rows := by
  apply List.ext_getElem
  · simp [hLength]
  · intro i _ hi
    rw [List.getElem_ofFn, List.getElem?_eq_getElem hi]
    rfl

private theorem strippedVertex_injective {V : Type*} {g : V} {p : {x : V // x ≠ g}} :
    Function.Injective (fun v : {x : {x : V // x ≠ g} // x ≠ p} => v.val.val) :=
  fun _ _ h => Subtype.ext (Subtype.ext h)

/-- The shallow two-child construction on an actual tree with a leaf root. -/
theorem rootedInteger_of_shallow_two_chart {V : Type} [Finite V] {G : SimpleGraph V}
    (hG : G.IsTree) {g p : V} (hLeaf : IsLeafAt G g p)
    (O : RootedOrientation (belowLeaf G g) (belowLeafRoot hLeaf)) (S : O.ShallowTwoChart)
    (hCover : ∀ v, v ∈ S.vertexOrder) (hUnique : S.vertexOrder.Nodup) :
    ∃ label : V → ℤ, IsRootedIntegerLabelling G g label := by
  classical
  let tape := S.C.shifts
  obtain ⟨first, rest, htape⟩ := List.exists_cons_of_ne_nil (l := tape) (by
    intro hNil
    have hLen : tape.length = S.n := S.C.shifts_length
    rw [hNil, List.length_nil] at hLen
    exact (Nat.ne_of_gt S.positive) hLen.symm)
  have hEarlier := S.C.shifts_earlier
  change EarlierParents [root] start tape at hEarlier
  rw [htape] at hEarlier
  obtain ⟨base, starts, hStarts, hSchedule⟩ :=
    shallow_two_nonleaf first rest S.b S.k S.m S.atP hEarlier
  rw [← htape] at hSchedule
  let s := output plus start tape
  let val := evaluatePair base
  let vp := val (shallowP s)
  let vz := val (shallowZ s)
  let vu := val (asLinear s)
  let vt := val (asLinear root)
  let delta := val (shallowShift s S.atP)
  let missing := val (prependRow (shallowR s S.b) (shallowShift s S.atP) S.k)
  let zValues := (shallowZRows s S.b).map val
  let extraValues := (shallowLastRows s S.b S.k S.atP).map val
  let zval (i : Fin S.b) := zValues[i.val]?.getD 0
  let eval (i : Fin S.k) := extraValues[i.val]?.getD 0
  let pairVal (i : Fin S.m) := starts[i.val]?.getD 0
  let vval (i : Fin (S.n + 1)) := val (asLinear (S.C.coeffAt i))
  let A := List.ofFn fun i => ((S.v i).val.val, vval i)
  let B := List.ofFn fun i => ((S.zLeaf i).val.val, zval i)
  let C := List.ofFn fun i => ((S.extraLeaf i).val.val, eval i)
  let P := (List.ofFn fun i => [((S.pairedP i).val.val, pairVal i),
    ((S.pairedU i).val.val, pairVal i + vp)]).flatten
  let rows := (g, 0) :: (p, vp) :: (S.z.val.val, vz) :: (A ++ (S.u.val.val, vu) :: (B ++ C ++ P))
  let label := rowLabel rows
  let vertices := rows.map Prod.fst
  have hVertexKeys : vertices = g :: p :: S.vertexOrder.map (fun v => v.val.val) := by
    simp [vertices, rows, ShallowTwoChart.vertexOrder, ShallowTwoChart.pairOrder, A, B, C, P,
      List.map_ofFn, List.map_flatten, Function.comp_def]
  have hKeys : vertices.Nodup := by
    rw [hVertexKeys]
    have hTail := hUnique.map strippedVertex_injective
    refine List.nodup_cons.mpr ⟨?_, List.nodup_cons.mpr ⟨?_, hTail⟩⟩
    · intro h
      rcases List.mem_cons.mp h with hp | h
      · exact hLeaf.ne hp
      · obtain ⟨v, _, hv⟩ := List.mem_map.mp h
        exact v.val.property hv
    · intro h
      obtain ⟨v, _, hv⟩ := List.mem_map.mp h
      exact v.property (Subtype.ext hv)
  have hVertices (x : V) : x ∈ vertices := by
    rw [hVertexKeys]
    by_cases hx : x = g
    · simp [hx]
    by_cases hp : x = p
    · simp [hp]
    have hx' : (⟨x, hx⟩ : {x : V // x ≠ g}) ≠ belowLeafRoot hLeaf :=
      fun h => hp (congrArg Subtype.val h)
    exact List.mem_cons_of_mem _ (List.mem_cons_of_mem _ (List.mem_map.mpr ⟨⟨⟨x, hx⟩, hx'⟩, hCover _, rfl⟩))
  have hRow {x : V} {a : ℤ} (h : (x, a) ∈ rows) : label x = a := rowLabel_of_mem hKeys h
  have hg : label g = 0 := hRow (by simp [rows])
  have hp : label p = vp := hRow (by simp [rows])
  have hz : label S.z.val.val = vz := hRow (by simp [rows])
  have hu : label S.u.val.val = vu := hRow (by simp [rows])
  have hV (i : Fin (S.n + 1)) : label (S.v i).val.val = vval i := hRow (by
    simp only [rows, List.mem_cons, List.mem_append]
    exact Or.inr (Or.inr (Or.inr (Or.inl (List.mem_ofFn.mpr ⟨i, rfl⟩)))))
  have hZ (i : Fin S.b) : label (S.zLeaf i).val.val = zval i := hRow (by
    simp only [rows, List.mem_cons, List.mem_append]
    exact Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inl (Or.inl (List.mem_ofFn.mpr ⟨i, rfl⟩))))))))
  have hExtra (i : Fin S.k) : label (S.extraLeaf i).val.val = eval i := hRow (by
    simp only [rows, List.mem_cons, List.mem_append]
    exact Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inl (Or.inr (List.mem_ofFn.mpr ⟨i, rfl⟩))))))))
  have hPairMem (i : Fin S.m) {entry : V × ℤ} (he : entry ∈
      [((S.pairedP i).val.val, pairVal i), ((S.pairedU i).val.val, pairVal i + vp)]) : entry ∈ rows := by
    have hP : entry ∈ P := List.mem_flatten.mpr ⟨_, List.mem_ofFn.mpr ⟨i, rfl⟩, he⟩
    simp [rows, hP]
  have hPairP (i : Fin S.m) : label (S.pairedP i).val.val = pairVal i := hRow (hPairMem i (by simp))
  have hPairU (i : Fin S.m) : label (S.pairedU i).val.val = pairVal i + vp := hRow (hPairMem i (by simp))
  have hZValues : List.ofFn zval = zValues := ofFn_rows _ (by simp [zValues]) 0
  have hExtraValues : List.ofFn eval = extraValues := ofFn_rows _ (by simp [extraValues]) 0
  have hStartsList : List.ofFn pairVal = starts := ofFn_rows _ hStarts 0
  have hVValues : List.ofFn vval = (root :: labels plus start tape).map (val ∘ asLinear) := by
    change (List.ofFn ((val ∘ asLinear) ∘ S.C.coeffAt)) = _
    rw [← List.map_ofFn, S.C.coefficients_in_order]
    rfl
  have hRows : vertices.map label = (0 :: (shallowTwoForms tape S.b S.k S.atP).map val) ++ oppositeRows vp starts := by
    rw [map_rowLabel hKeys, shallow_two_vertex_blocks]
    have hPairValues : P.map Prod.snd = oppositeRows vp starts := by
      rw [← hStartsList]
      simp [P, oppositeRows, List.map_flatten, List.flatMap_def, List.map_ofFn, Function.comp_def]
    have hA : A.map Prod.snd = List.ofFn vval := by simp [A, List.map_ofFn, Function.comp_def]
    have hB : B.map Prod.snd = List.ofFn zval := by simp [B, List.map_ofFn, Function.comp_def]
    have hC : C.map Prod.snd = List.ofFn eval := by simp [C, List.map_ofFn, Function.comp_def]
    simp only [rows, List.map_cons, List.map_append, hA, hB, hC, hPairValues, hVValues,
      hZValues, hExtraValues, List.cons_append, List.nil_append, List.append_assoc]
    rfl
  let colour (v : {x : {x : V // x ≠ g} // x ≠ belowLeafRoot hLeaf}) :=
    label v.val.val + label (O.parent v).val
  have hP0 : colour S.u = vp + vu := by
    simp only [colour, S.parent_u, hu]
    change vu + label p = _
    rw [hp, add_comm]
  have hT0 : colour (S.v 0) = vp + vt := by
    simp only [colour, S.parent_v0, hV, vval, IndexedBranch.coeffAt_root]
    change vt + label p = _
    rw [hp, add_comm]
  have hZ0 : colour S.z = vu + vz := by simp [colour, S.parent_z, hz, hu, add_comm]
  have hZColour (i : Fin S.b) : colour (S.zLeaf i) = zval i + vz := by
    simp [colour, S.parent_zLeaf, hZ, hz]
  have hExtraColour (i : Fin S.k) : colour (S.extraLeaf i) = eval i + delta := by
    have hDelta : delta = (if S.atP then vp else vu) := shallow_shift_value base s S.atP
    simp only [colour, S.parent_extra, hExtra, hDelta]
    cases he : S.atP
    · simpa only [Bool.false_eq_true, ↓reduceIte] using congrArg (eval i + ·) hu
    · have hp' : label (belowLeafRoot hLeaf).val = vp := hp
      simpa only [↓reduceIte] using congrArg (eval i + ·) hp'
  have hProperColour : (List.ofFn fun i : Fin S.n => S.v i.succ).map colour =
      (colours plus start tape).map (val ∘ asLinear) := by
    change _ = (colours plus start S.C.shifts).map (val ∘ asLinear)
    rw [S.C.properColours_in_order]
    simp only [List.map_ofFn]
    apply congrArg List.ofFn
    funext i
    simp only [Function.comp_apply, as_linear_add_pair, colour, S.parent_v, hV, vval]
    exact (evaluate_pair_add base _ _).symm
  have hPairColour : S.pairOrder.map colour = oppositeColours vp starts := by
    have hu' : vu = -vp := by
      have h := shallowP_add_u base s
      change vp + vu = 0 at h
      omega
    have hOne (i : Fin S.m) : colour (S.pairedP i) = pairVal i + vp := by
      simp only [colour, S.parent_pairedP, hPairP]
      change pairVal i + label p = _
      rw [hp]
    have hTwo (i : Fin S.m) : colour (S.pairedU i) = pairVal i + vp + (-vp) := by
      simp [colour, S.parent_pairedU, hPairU, hu, hu']
    rw [← hStartsList]
    simp [ShallowTwoChart.pairOrder, oppositeColours, List.map_flatten, List.flatMap_def,
      List.map_ofFn, Function.comp_def, hOne, hTwo]
  have hAllColours : label p :: S.colourOrder.map colour =
      shallowTwoColours base tape S.b S.k S.atP ++ oppositeColours vp starts := by
    rw [shallow_two_colour_blocks, hp]
    simp only [ShallowTwoChart.colourOrder, List.map_append, List.map_cons,
      hP0, hT0, hZ0, hPairColour, hProperColour, List.cons_append, List.nil_append, List.append_assoc]
    have hOne : (List.ofFn S.extraLeaf).map colour = extraValues.map (· + delta) := by
      rw [← hExtraValues, List.map_ofFn, List.map_ofFn]
      exact congrArg List.ofFn (funext hExtraColour)
    have hTwo : (List.ofFn S.zLeaf).map colour = zValues.map (· + vz) := by
      rw [← hZValues, List.map_ofFn, List.map_ofFn]
      exact congrArg List.ofFn (funext hZColour)
    rw [hOne, hTwo]
    simp only [extraValues, zValues, List.map_map, Function.comp_def]
    rfl
  refine ⟨label, rootedInteger_of_belowLeaf_parent_certificate hG hLeaf label hg O vertices hVertices
    S.colourOrder (fun v => (S.mem_colourOrder_iff v).mpr (hCover v)) missing ?_ ?_⟩
  · rw [hRows]
    exact hSchedule.1
  · change (missing :: label p :: S.colourOrder.map colour).Perm (vertices.map label)
    rw [show missing :: label p :: S.colourOrder.map colour = missing :: (label p :: S.colourOrder.map colour) by rfl,
      hAllColours, hRows]
    exact hSchedule.2

end HarmoniousTrees
