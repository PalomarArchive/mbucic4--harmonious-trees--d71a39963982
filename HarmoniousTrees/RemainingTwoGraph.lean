module

public import HarmoniousTrees.RemainingGraphCertificates
public import HarmoniousTrees.RemainingRooted

@[expose] public section

/-!
The exceptional two-children case, including the change of graph edge order
when there is one residual child.
-/

namespace HarmoniousTrees

open RootedOrientation RootedChains ShallowBranches RemainingRooted

def twoEachChainA {X : Type*} (a extraU : X) (r t : ℕ) : List X :=
  if r + t = 1 then [a] else [a, extraU]

def twoEachChainB {X : Type*} (b extraU extraV : X) (aLeaves bLeaves : List X) : List X :=
  if aLeaves.length + bLeaves.length = 1 then [b] ++ (aLeaves ++ [extraV, extraU])
  else [b, extraV] ++ (bLeaves ++ aLeaves)

theorem twoEachChains_perm {X : Type*} (a b extraU extraV : X) (aLeaves bLeaves : List X)
    (hOrder : bLeaves.length ≤ aLeaves.length) :
    (twoEachChainA a extraU aLeaves.length bLeaves.length ++
      twoEachChainB b extraU extraV aLeaves bLeaves).Perm
      ([a, extraU, b, extraV] ++ (aLeaves ++ bLeaves)) := by
  by_cases hm : aLeaves.length + bLeaves.length = 1
  · have hb : bLeaves = [] := List.length_eq_zero_iff.mp (by omega)
    have h₁ : ([extraU, b, extraV] ++ aLeaves).Perm (b :: extraV :: (aLeaves ++ [extraU])) :=
      (List.perm_append_singleton extraU (b :: extraV :: aLeaves)).symm
    have h₂ : (b :: extraV :: (aLeaves ++ [extraU])).Perm (b :: (aLeaves ++ [extraV, extraU])) :=
      (List.perm_middle (a := extraV) (l₁ := aLeaves) (l₂ := [extraU])).symm.cons b
    rw [twoEachChainA, twoEachChainB, ite_eq_left hm, ite_eq_left hm, hb]
    simpa only [List.append_nil, List.cons_append,
      List.nil_append] using ((h₁.trans h₂).symm.cons a)
  · simpa only [twoEachChainA, twoEachChainB, ite_eq_right hm, List.cons_append, List.nil_append] using
      (List.perm_append_comm (l₁ := bLeaves) (l₂ := aLeaves)).append_left [a, extraU, b, extraV]

private theorem evaluate_pair_add (base : ℤ) (x y : LinearCoeff) :
    evaluatePair base (addPair x y) = evaluatePair base x + evaluatePair base y := by
  simp [evaluatePair, evaluate, addPair]
  ring

set_option maxHeartbeats 800000 in
theorem rootedInteger_of_remaining_two_chart {V : Type*} [Finite V] {G : SimpleGraph V}
    (hG : G.IsTree) {g p : V} (hLeaf : IsLeafAt G g p)
    (O : RootedOrientation (belowLeaf G g) (belowLeafRoot hLeaf))
    (u v a b c d extraU extraV : {w : {x : V // x ≠ g} // w ≠ belowLeafRoot hLeaf})
    (older aLeaves bLeaves : List {w : {x : V // x ≠ g} // w ≠ belowLeafRoot hLeaf})
    (F : O.OrderedForest [d, c] older) (plan : List ℕ) (hSlots : F.slots = 0 :: 2 :: plan)
    (hu : O.parent u = belowLeafRoot hLeaf) (hv : O.parent v = belowLeafRoot hLeaf)
    (ha : O.parent a = u.val) (hb : O.parent b = v.val)
    (hc : O.parent c = a.val) (hd : O.parent d = b.val)
    (hExtraU : O.parent extraU = u.val) (hExtraV : O.parent extraV = v.val)
    (hA : ∀ w ∈ aLeaves, O.parent w = a.val) (hB : ∀ w ∈ bLeaves, O.parent w = b.val)
    (hOrder : bLeaves.length ≤ aLeaves.length)
    (hKeys : ([u, v] ++ (([a, extraU, b, extraV] ++ (aLeaves ++ bLeaves)) ++
      ([c, d] ++ older))).Nodup)
    (hCover : ∀ w, w ∈ [u, v] ++ (([a, extraU, b, extraV] ++ (aLeaves ++ bLeaves)) ++
      ([c, d] ++ older))) :
    ∃ label : V → ℤ, IsRootedIntegerLabelling G g label ∧ label p = 0 := by
  classical
  let pOld := belowLeafRoot hLeaf
  let r := aLeaves.length
  let t := bLeaves.length
  let run := extremeRun 1 1 [1, -1] (0 :: 2 :: plan)
  let P := twoEachPlan run.high run.depth r t
  have hValid : ValidSlots 4 plan := by
    have h : ValidSlots 2 F.slots := F.slots_valid
    rw [hSlots] at h
    exact h.2.2
  obtain ⟨base, hNodup, hPerm⟩ := remaining_two_children plan hValid r t hOrder
  let f := evaluatePair base
  let axis := f ∘ doubledAxis
  let aChain := twoEachChainA a extraU r t
  let bChain := twoEachChainB b extraU extraV aLeaves bLeaves
  let aValues := (labels addPair pairA P.aShifts).map f
  let bValues := (labels addPair pairB P.bShifts).map f
  let aRows := (aChain.map Subtype.val).zip aValues
  let bRows := (bChain.map Subtype.val).zip bValues
  let oRows := (older.map Subtype.val).zip (run.rows.map axis)
  let rows := [(pOld, (0 : ℤ)), (u.val, f P.u), (v.val, f P.v)] ++
    (aRows ++ (bRows ++ ([(c.val, axis 1), (d.val, axis (-1))] ++ oRows)))
  have hALength : (aChain.map Subtype.val).length = aValues.length := by
    by_cases hm : r + t = 1 <;>
      simp [aChain, twoEachChainA, aValues, P, twoEachPlan, TwoEachPlan.aShifts, hm]
  have hBLength : (bChain.map Subtype.val).length = bValues.length := by
    by_cases hm : r + t = 1 <;>
      simp [bChain, twoEachChainB, bValues, P, twoEachPlan, TwoEachPlan.bShifts, hm, r, t]
    omega
  have hOLength : (older.map Subtype.val).length = (run.rows.map axis).length := by
    have h := F.slots_length
    rw [hSlots] at h
    simpa [run] using h.symm
  have hAFst : aRows.map Prod.fst = aChain.map Subtype.val := List.map_fst_zip hALength.le
  have hBFst : bRows.map Prod.fst = bChain.map Subtype.val := List.map_fst_zip hBLength.le
  have hOFst : oRows.map Prod.fst = older.map Subtype.val := List.map_fst_zip hOLength.le
  have hASnd : aRows.map Prod.snd = aValues := List.map_snd_zip hALength.ge
  have hBSnd : bRows.map Prod.snd = bValues := List.map_snd_zip hBLength.ge
  have hOSnd : oRows.map Prod.snd = run.rows.map axis := List.map_snd_zip hOLength.ge
  have hListPerm := ((twoEachChains_perm a b extraU extraV aLeaves bLeaves hOrder).append_right
    ([c, d] ++ older)).append_left [u, v]
  let keys := [u, v] ++ ((aChain ++ bChain) ++ ([c, d] ++ older))
  have hLocalKeys : keys.Nodup := hListPerm.nodup_iff.mpr hKeys
  have hLocalCover (w : {w : {x : V // x ≠ g} // w ≠ pOld}) : w ∈ keys :=
    hListPerm.mem_iff.mpr (hCover w)
  have hRowKeys : rows.map Prod.fst = pOld :: keys.map Subtype.val := by
    simp only [rows, keys, List.map_append, List.map_cons, List.cons_append,
      List.nil_append, hAFst, hBFst, hOFst, List.append_assoc]
  have hTableKeys : (rows.map Prod.fst).Nodup := by
    rw [hRowKeys]
    refine List.nodup_cons.mpr ⟨?_, hLocalKeys.map Subtype.val_injective⟩
    intro h
    obtain ⟨w, _, he⟩ := List.mem_map.mp h
    exact w.property he
  let old := rowLabel rows
  let label (w : V) : ℤ := if hw : w ≠ g then old ⟨w, hw⟩ else 0
  have hLabel (w : {x : V // x ≠ g}) : label w.val = old w := by
    change (if hw : w.val ≠ g then old ⟨w.val, hw⟩ else 0) = old w
    rw [dite_eq_left w.property]
  have hVal {w : {x : V // x ≠ g}} {value : ℤ} (h : (w, value) ∈ rows) : label w.val = value :=
    (hLabel w).trans (rowLabel_of_mem hTableKeys h)
  have hp0 : label p = 0 := hVal (w := pOld) (by simp [rows])
  have hU : label u.val.val = f P.u := hVal (w := u.val) (by simp [rows])
  have hV : label v.val.val = f P.v := hVal (w := v.val) (by simp [rows])
  have hC : label c.val.val = axis 1 := hVal (w := c.val) (by simp [rows])
  have hD : label d.val.val = axis (-1) := hVal (w := d.val) (by simp [rows])
  have hZipped (vertices : List {w : {x : V // x ≠ g} // w ≠ pOld}) (values : List ℤ)
      (hLen : (vertices.map Subtype.val).length = values.length)
      (hInc : ∀ entry ∈ (vertices.map Subtype.val).zip values, entry ∈ rows) :
      vertices.map (fun w => label w.val.val) = values := by
    have h := rowLabel_map_of_rows hTableKeys hInc
    rw [List.map_fst_zip hLen.le, List.map_snd_zip hLen.ge] at h
    simpa only [List.map_map, Function.comp_def, hLabel] using h
  have hAMap : aChain.map (fun w => label w.val.val) = aValues := hZipped aChain aValues hALength
    (fun w hw => List.mem_append_right _ (List.mem_append_left _ hw))
  have hBMap : bChain.map (fun w => label w.val.val) = bValues := hZipped bChain bValues hBLength
    (fun w hw => List.mem_append_right _ (List.mem_append_right _ (List.mem_append_left _ hw)))
  have hOMap : older.map (fun w => label w.val.val) = run.rows.map axis := hZipped older _ hOLength
    (fun w hw => List.mem_append_right _ (List.mem_append_right _ (List.mem_append_right _
      (List.mem_append_right _ hw))))
  have hAValue : label a.val.val = f pairA := by
    have h := congrArg List.head? hAMap
    by_cases he : r + t = 1 <;>
      simpa only [aChain, twoEachChainA, he, ite_true, ite_false, aValues, TwoEachPlan.aShifts,
        labels, List.map_cons, List.head?_cons, Option.some.injEq] using h
  have hBValue : label b.val.val = f pairB := by
    have h := congrArg List.head? hBMap
    by_cases he : aLeaves.length + bLeaves.length = 1 <;>
      simpa only [bChain, twoEachChainB, he, ite_true, ite_false, bValues, TwoEachPlan.bShifts,
        labels, List.map_cons, List.cons_append, List.nil_append, List.head?_cons, Option.some.injEq] using h
  have hALeafMap : aLeaves.map (fun w => label (O.parent w).val) = List.replicate r (f pairA) := by
    rw [← List.map_const]
    apply List.map_congr_left
    intro w hw
    rw [hA w hw, hAValue]
    rfl
  have hBLeafMap : bLeaves.map (fun w => label (O.parent w).val) = List.replicate t (f pairB) := by
    rw [← List.map_const]
    apply List.map_congr_left
    intro w hw
    rw [hB w hw, hBValue]
    rfl
  have hAParents : aChain.map (fun w => label (O.parent w).val) = P.aShifts.map f := by
    by_cases hm : r + t = 1 <;>
      simp [aChain, twoEachChainA, P, twoEachPlan, TwoEachPlan.aShifts, hm, ha, hExtraU, hU]
  have hBParents : bChain.map (fun w => label (O.parent w).val) = P.bShifts.map f := by
    by_cases hm : r + t = 1
    · have hr : r = 1 := by omega
      have hm' : aLeaves.length + bLeaves.length = 1 := hm
      have hP : P = ⟨exceptionalU run.depth, exceptionalV run.high run.depth, [],
        [pairA, exceptionalV run.high run.depth, exceptionalU run.depth]⟩ := ite_eq_left hm
      rw [hP] at hU hV ⊢
      simp only [bChain, twoEachChainB, ite_eq_left hm', List.map_append, List.map_cons, List.map_nil,
        hALeafMap, hr, List.replicate_succ, List.replicate_zero, hb, hExtraV, hExtraU, hU, hV,
        TwoEachPlan.bShifts, List.cons_append, List.nil_append]
    · have hm' : ¬ aLeaves.length + bLeaves.length = 1 := hm
      simp only [bChain, twoEachChainB, ite_eq_right hm', List.map_append, List.map_cons,
        hBLeafMap, hALeafMap, hb, hExtraV, hV, P, twoEachPlan, ite_eq_right hm,
        TwoEachPlan.bShifts, List.map_replicate, List.cons_append, List.nil_append]
  let colour (w : {w : {x : V // x ≠ g} // w ≠ pOld}) := label w.val.val + label (O.parent w).val
  have hAdd : ∀ x y, f (addPair x y) = f x + f y := evaluate_pair_add base
  have hAxisAdd (x y : ℤ) : axis (x + y) = axis x + axis y := by
    change f (doubledAxis (x + y)) = f (doubledAxis x) + f (doubledAxis y)
    rw [← hAdd]
    apply congrArg f
    simp only [doubledAxis, addPair]
    apply Prod.ext <;> ring
  have hChainColours (vertices : List {w : {x : V // x ≠ g} // w ≠ pOld})
      (input : LinearCoeff) (shifts : List LinearCoeff)
      (hV : vertices.map (fun w => label w.val.val) = (labels addPair input shifts).map f)
      (hP : vertices.map (fun w => label (O.parent w).val) = shifts.map f) :
      vertices.map colour = (colours addPair input shifts).map f := by
    change vertices.map (fun w => Int.add (label w.val.val) (label (O.parent w).val)) = _
    rw [map_endpoint_sums _ Int.add, hV, hP, ← map_chain_labels addPair Int.add f hAdd,
      ← map_chain_colours addPair Int.add f hAdd, colours_eq_zip_labels]
  have hAColours := hChainColours aChain pairA P.aShifts hAMap hAParents
  have hBColours := hChainColours bChain pairB P.bShifts hBMap hBParents
  have hOColours : older.map colour = run.colours.map axis := by
    rw [show run = extremeRun 1 1 [1, -1] F.slots by rw [hSlots]]
    apply F.mapped_edge_colours (fun w => label w.val) (· + ·) axis hAxisAdd 1 1 [1, -1]
    · simp only [List.map_cons, Function.comp_def, hD, hC]
      rfl
    · simpa only [hSlots, run, Function.comp_def] using hOMap
  have hCu : colour u = f P.u := by
    change label u.val.val + label (O.parent u).val = f P.u
    rw [hu, hU, show label (belowLeafRoot hLeaf).val = 0 from hp0, add_zero]
  have hCv : colour v = f P.v := by
    change label v.val.val + label (O.parent v).val = f P.v
    rw [hv, hV, show label (belowLeafRoot hLeaf).val = 0 from hp0, add_zero]
  have hCc : colour c = f (addPair pairA (doubledAxis 1)) := by
    change label c.val.val + label (O.parent c).val = f (addPair pairA (doubledAxis 1))
    rw [hc, hC, hAValue, hAdd, add_comm]
    rfl
  have hCd : colour d = f (addPair pairB (doubledAxis (-1))) := by
    change label d.val.val + label (O.parent d).val = f (addPair pairB (doubledAxis (-1)))
    rw [hd, hD, hBValue, hAdd, add_comm]
    rfl
  let ordering := [u, v, d] ++ (aChain ++ ([c] ++ (bChain ++ older)))
  have hOrdering (w : {w : {x : V // x ≠ g} // w ≠ pOld}) : w ∈ ordering := by
    have h := hLocalCover w
    simp only [ordering, keys, List.mem_append, List.mem_cons, List.not_mem_nil, or_false] at h ⊢
    clear * - h
    tauto
  have hVertices (w : {x : V // x ≠ g}) : w ∈ rows.map Prod.fst := by
    rw [hRowKeys]
    by_cases he : w = pOld
    · exact List.mem_cons.mpr (Or.inl he)
    · exact List.mem_cons_of_mem _ (List.mem_map_of_mem (f := Subtype.val) (hLocalCover ⟨w, he⟩))
  have hFZero : f (0, 0) = 0 := by simp [f, evaluatePair, evaluate]
  have hValues : (rows.map Prod.fst).map (fun w => label w.val) =
      (((0, 0) : LinearCoeff) :: (P.rows ++ ([1, -1] ++ run.rows).map doubledAxis)).map f := by
    have hEval : (rows.map Prod.fst).map (fun w => label w.val) = rows.map Prod.snd :=
      (List.map_congr_left (fun w _ => hLabel w)).trans (map_rowLabel hTableKeys)
    rw [hEval]
    simp only [rows, TwoEachPlan.rows, List.map_append, List.map_cons, hASnd, hBSnd,
      hOSnd, List.map_map, hFZero, axis, aValues, bValues, List.cons_append, List.nil_append,
      List.append_assoc, Function.comp_apply]
  have hColours : 0 :: ordering.map colour =
      ([((0, 0) : LinearCoeff), P.u, P.v] ++
        ((addPair pairB (doubledAxis (-1)) :: colours addPair pairA P.aShifts) ++
          ((addPair pairA (doubledAxis 1) :: colours addPair pairB P.bShifts) ++
            run.colours.map doubledAxis))).map f := by
    simp only [ordering, List.map_cons, List.map_append, hCu, hCv, hCc, hCd,
      hAColours, hBColours, hOColours, hFZero, axis, List.map_map, List.cons_append, List.nil_append]
  change ((((0, 0) : LinearCoeff) :: (P.rows ++ ([1, -1] ++ run.rows).map doubledAxis)).map f).Nodup at hNodup
  change (([((0, 0) : LinearCoeff), P.u, P.v] ++
      ((addPair pairB (doubledAxis (-1)) :: colours addPair pairA P.aShifts) ++
        ((addPair pairA (doubledAxis 1) :: colours addPair pairB P.bShifts) ++
          run.colours.map doubledAxis))).map f).Perm
    ((((0, 0) : LinearCoeff) :: (P.rows ++ ([1, -1] ++ run.rows).map doubledAxis)).map f) at hPerm
  rw [← hValues] at hNodup
  rw [← hColours, ← hValues] at hPerm
  exact ⟨label, rootedInteger_of_belowLeaf_double_zero hG hLeaf label (by simp [label]) hp0 O
    (rows.map Prod.fst) hVertices ordering hOrdering hNodup hPerm, hp0⟩

end HarmoniousTrees
