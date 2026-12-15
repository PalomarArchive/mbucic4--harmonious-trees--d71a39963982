module

public import HarmoniousTrees.TwoRootedChains
public import HarmoniousTrees.RemainingGraphCertificates

@[expose] public section

/-! Specialize the two-chain forms after their incoming edges have been identified. -/

namespace HarmoniousTrees

open RootedOrientation RootedChains TwoRootedChains

/-- A pair of closed chains extends a finite partial rooted labelling, once the forms are
attached to the actual vertices and their original parent incidences. -/
theorem rootedInteger_of_two_chain_forms {V : Type} [Finite V] {G : SimpleGraph V}
    (hG : G.IsTree) {g p : V} (hLeaf : IsLeafAt G g p)
    (O : RootedOrientation (belowLeaf G g) (belowLeafRoot hLeaf))
    (plan : TwoChainPlan) (multiples : List ℤ) (hMultiples : multiples.Nodup)
    (form : {x : V // x ≠ g} → ForkForm)
    (old new : List {x : {x : V // x ≠ g} // x ≠ belowLeafRoot hLeaf})
    (hCover : ∀ w, w ∈ old ++ new)
    (hOldLabels : (form (belowLeafRoot hLeaf) :: old.map (fun w => form w.val)) =
      multiples.map (axisForm plan.scale))
    (hOldColours : (form (belowLeafRoot hLeaf) :: old.map (fun w => forkAdd (form w.val) (form (O.parent w)))).Perm
      (form (belowLeafRoot hLeaf) :: old.map (fun w => form w.val)))
    (hNewLabels : (new.map (fun w => form w.val)).Perm plan.forms)
    (hNewColours : (new.map (fun w => forkAdd (form w.val) (form (O.parent w)))).Perm plan.colours) :
    ∃ label : V → ℤ, IsRootedIntegerLabelling G g label ∧
      ∀ w : {x : V // x ≠ g}, ∀ m : ℤ, form w = axisForm plan.scale m →
        m = 0 → label w.val = 0 := by
  classical
  obtain ⟨base, hPositive, hRowsNodup, hExclude, hNewPerm⟩ := two_closing_chains plan multiples
  let ev := evaluateFork base
  let a := ev (axisForm plan.scale 1)
  let label (w : V) := if hw : w ≠ g then ev (form ⟨w, hw⟩) else 0
  let vertices := belowLeafRoot hLeaf :: (old ++ new).map Subtype.val
  have hLabel (w : {x : V // x ≠ g}) : label w.val = ev (form w) := by
    simp [label, w.property]
  have hg : label g = 0 := by simp [label]
  have hP : label p = ev (form (belowLeafRoot hLeaf)) := hLabel (belowLeafRoot hLeaf)
  have hAllVertices (w : {x : V // x ≠ g}) : w ∈ vertices := by
    by_cases hw : w = belowLeafRoot hLeaf
    · exact List.mem_cons.mpr (Or.inl hw)
    · exact List.mem_cons_of_mem _ (List.mem_map_of_mem (hCover ⟨w, hw⟩))
  have hOldValues : (label p :: old.map (fun w => label w.val.val)) = multiples.map (· * a) := by
    have h := congrArg (List.map ev) hOldLabels
    simp only [List.map_cons, List.map_map, Function.comp_def] at h
    simp only [hP, hLabel]
    rw [h]
    exact List.map_congr_left fun m _ => evaluate_axis_multiple base plan.scale m
  have hOldNo : (multiples.map (· * a)).Nodup := hMultiples.map <|
    fun _ _ h => mul_right_cancel₀ (ne_of_gt hPositive) h
  have hNewValues : (new.map (fun w => label w.val.val)).Perm (plan.forms.map ev) := by
    simpa only [hLabel, List.map_map, Function.comp_def] using hNewLabels.map ev
  have hNumericLabels : (vertices.map (fun w => label w.val)) =
      (label p :: old.map (fun w => label w.val.val)) ++ new.map (fun w => label w.val.val) := by
    simp only [vertices, List.map_cons, List.map_map, List.map_append, List.cons_append]
    rfl
  have hDistinctLabels : (vertices.map (fun w => label w.val)).Nodup := by
    rw [hNumericLabels, hOldValues]
    apply ((hNewValues.append_left _).nodup_iff).mpr
    refine List.nodup_append.mpr ⟨hOldNo, hRowsNodup, ?_⟩
    intro x hx y hy he
    obtain ⟨m, hm, rfl⟩ := List.mem_map.mp hx
    exact hExclude m hm (he.symm ▸ hy)
  have hOldNumeric : (label p :: old.map (fun w => label w.val.val + label (O.parent w).val)).Perm
      (label p :: old.map (fun w => label w.val.val)) := by
    simpa only [hP, hLabel, List.map_cons, List.map_map, Function.comp_def,
      evaluate_fork_add, ev] using hOldColours.map ev
  have hNewNumeric : (new.map (fun w => label w.val.val + label (O.parent w).val)).Perm
      (new.map (fun w => label w.val.val)) := by
    have he : (new.map (fun w => label w.val.val + label (O.parent w).val)).Perm (plan.colours.map ev) := by
      simpa only [hLabel, List.map_map, Function.comp_def, evaluate_fork_add, ev] using hNewColours.map ev
    exact he.trans (hNewPerm.trans hNewValues.symm)
  refine ⟨label, rootedInteger_of_belowLeaf_repeated_zero hG hLeaf label hg O vertices hAllVertices
    (old ++ new) hCover hDistinctLabels ?_, ?_⟩
  · rw [hNumericLabels, List.map_append, ← List.cons_append]
    exact hOldNumeric.append hNewNumeric
  · intro w m hw hm
    subst m
    rw [hLabel, hw]
    simp [ev, evaluateFork, evaluate, axisForm]

end HarmoniousTrees
