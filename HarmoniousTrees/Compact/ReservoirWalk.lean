module

public import HarmoniousTrees.Compact.AuxiliaryReturn

@[expose] public section

/-! The reservoir's fixed prefix and suffix protect all other sites. -/

namespace HarmoniousTrees.Compact

def reservoirWalkLeast (Q guard : ℤ) (shifts : List ℤ) : ℤ :=
  walkFinish guard (-50 * Q) shifts - 20 * Q

def reservoirWalkSites (Q guard : ℤ) (shifts : List ℤ) : List ℤ :=
  ((straightRun Q (reservoirWalkLeast Q guard shifts) 19).interior ++ auxiliaryTrace guard (-50 * Q) shifts) ++
    (-50 * Q) :: (straightRun Q (-50 * Q) 49).interior

def reservoirWalkReturn (Q guard : ℤ) (shifts : List ℤ) (inside : ℤ → ℤ → List ℤ) : LeafRoute :=
  (auxiliaryReturn guard inside (straightRun Q (reservoirWalkLeast Q guard shifts) 19) (-50 * Q) shifts).join
    (straightRun Q (-50 * Q) 49)

theorem reservoirWalkSites_length_le (Q guard : ℤ) (shifts : List ℤ) :
    (reservoirWalkLeast Q guard shifts :: reservoirWalkSites Q guard shifts).length ≤ 70 + 3 * shifts.length := by
  have h := auxiliaryTrace_length_le guard (-50 * Q) shifts
  simp only [reservoirWalkSites, List.length_cons, List.length_append, straightRun_interior_length]
  omega

theorem reservoirWalkLeast_formula (Q guard : ℤ) (shifts : List ℤ) :
    reservoirWalkLeast Q guard shifts =
      -70 * Q - shifts.sum - 2 * guard * (shifts.countP (fun d => decide (d < 0)) : ℕ) := by
  rw [reservoirWalkLeast, walkFinish_eq]
  ring

theorem reservoirWalkLeast_span {Q guard shiftBudget : ℤ} (hGuard : 0 ≤ guard)
    (shifts : List ℤ) (hSum : shifts.sum ≤ shiftBudget) {n : ℕ} (hCount : shifts.length ≤ n) :
    -(70 * Q + shiftBudget + 2 * guard * n) ≤ reservoirWalkLeast Q guard shifts := by
  rw [reservoirWalkLeast_formula]
  have hCountLe : shifts.countP (fun d => decide (d < 0)) ≤ n := List.countP_le_length.trans hCount
  have hi : (shifts.countP (fun d => decide (d < 0)) : ℤ) ≤ n := by exact_mod_cast hCountLe
  have hGuardMass := mul_le_mul_of_nonneg_left hi (show 0 ≤ 2 * guard by omega)
  omega

theorem reservoirWalkLeast_le {Q guard : ℤ} (hGuard : 0 < guard) (shifts : List ℤ)
    (hShifts : ∀ d ∈ shifts, AllowedShift guard d) : reservoirWalkLeast Q guard shifts ≤ -70 * Q := by
  have h := (auxiliary_trace_disjoint hGuard (-50 * Q) shifts hShifts).2.1
  simp only [reservoirWalkLeast]
  omega

@[simp] theorem reservoirWalkReturn_source (Q guard : ℤ) (shifts : List ℤ) (inside : ℤ → ℤ → List ℤ) :
    (reservoirWalkReturn Q guard shifts inside).source = reservoirWalkLeast Q guard shifts := by
  simp [reservoirWalkReturn, LeafRoute.join]

@[simp] theorem reservoirWalkReturn_target (Q guard : ℤ) (shifts : List ℤ) (inside : ℤ → ℤ → List ℤ) :
    (reservoirWalkReturn Q guard shifts inside).target = 0 := by
  simp only [reservoirWalkReturn, LeafRoute.join, straightRun_target]
  norm_num

private theorem reservoirWalkTail_target (Q guard : ℤ) (shifts : List ℤ) :
    (straightRun Q (reservoirWalkLeast Q guard shifts) 19).target = walkFinish guard (-50 * Q) shifts := by
  simp only [straightRun_target, reservoirWalkLeast]
  norm_num

theorem reservoirWalkReturn_inventory (Q guard : ℤ) (shifts : List ℤ) (inside : ℤ → ℤ → List ℤ) :
    (reservoirWalkReturn Q guard shifts inside).interior.Perm
      (reservoirWalkSites Q guard shifts ++ auxiliaryReturnSites guard inside (-50 * Q) shifts) := by
  let lead : ℤ := -50 * Q
  let tail := straightRun Q (reservoirWalkLeast Q guard shifts) 19
  let headRun := straightRun Q lead 49
  let trace := auxiliaryTrace guard lead shifts
  let sites := auxiliaryReturnSites guard inside lead shifts
  have ht : tail.target = walkFinish guard lead shifts := reservoirWalkTail_target Q guard shifts
  have hEnd := auxiliaryReturn_target guard inside tail lead shifts ht
  change ((auxiliaryReturn guard inside tail lead shifts).interior ++
    (auxiliaryReturn guard inside tail lead shifts).target :: headRun.interior).Perm
    (((tail.interior ++ trace) ++ lead :: headRun.interior) ++ sites)
  rw [hEnd]
  have hInv := auxiliaryReturn_inventory guard inside tail lead shifts ht
  refine (hInv.append_right (lead :: headRun.interior)).trans ?_
  have hSwap : (sites ++ (lead :: headRun.interior)).Perm ((lead :: headRun.interior) ++ sites) := List.perm_append_comm
  simpa only [List.append_assoc] using hSwap.append_left (tail.interior ++ trace)

theorem reservoirWalkReturn_shifts (Q guard : ℤ) (shifts : List ℤ) (inside : ℤ → ℤ → List ℤ) :
    ((reservoirWalkReturn Q guard shifts inside).arrows.map (fun a => a.2 - a.1)).Perm
      (List.replicate 70 Q ++ (auxiliaryPureReturnDemand guard inside (-50 * Q) shifts ++
        List.replicate (2 * shifts.countP (fun d => decide (d < 0))) guard)) := by
  let lead : ℤ := -50 * Q
  let tail := straightRun Q (reservoirWalkLeast Q guard shifts) 19
  let headRun := straightRun Q lead 49
  let insideWalk := auxiliaryReturn guard inside tail lead shifts
  have ht : tail.target = walkFinish guard lead shifts := reservoirWalkTail_target Q guard shifts
  have hEnd : insideWalk.target = headRun.source :=
    (auxiliaryReturn_target guard inside tail lead shifts ht).trans (straightRun_source Q lead 49).symm
  change ((insideWalk.join headRun).arrows.map (fun a => a.2 - a.1)).Perm _
  rw [LeafRoute.join_arrows _ _ hEnd, List.map_append, show (headRun.arrows.map (fun a => a.2 - a.1)) =
    List.replicate 50 Q from straightRun_shifts Q lead 49]
  have hRoute := auxiliaryReturn_shifts guard inside tail lead shifts ht
  rw [show (tail.arrows.map (fun a => a.2 - a.1)) = List.replicate 20 Q from straightRun_shifts Q _ 19] at hRoute
  refine (hRoute.append_right _).trans ?_
  have hSwap := List.perm_append_comm (l₁ := auxiliaryReturnDemand guard inside lead shifts) (l₂ := List.replicate 50 Q)
  have hFinal := (auxiliaryReturnDemand_inventory guard inside lead shifts).append_left (List.replicate 70 Q)
  have hStep : ((List.replicate 20 Q ++ auxiliaryReturnDemand guard inside lead shifts) ++ List.replicate 50 Q).Perm
      (List.replicate 20 Q ++ (List.replicate 50 Q ++ auxiliaryReturnDemand guard inside lead shifts)) := by
    simpa only [List.append_assoc] using hSwap.append_left (List.replicate 20 Q)
  rw [← List.append_assoc (List.replicate 20 Q) (List.replicate 50 Q), ← List.replicate_add] at hStep
  exact hStep.trans hFinal

theorem reservoirWalkSites_distinct {Q guard : ℤ} (hQ : 0 < Q) (hGuard : 0 < guard) (shifts : List ℤ)
    (hShifts : ∀ d ∈ shifts, AllowedShift guard d) :
    (reservoirWalkLeast Q guard shifts :: reservoirWalkSites Q guard shifts).Nodup ∧
      ∀ x ∈ reservoirWalkSites Q guard shifts, reservoirWalkLeast Q guard shifts < x ∧
        (x ≤ -50 * Q ∨ ∃ i : ℕ, 1 ≤ i ∧ i < 50 ∧ x = -(i : ℤ) * Q) := by
  let lead : ℤ := -50 * Q
  let finish := walkFinish guard lead shifts
  let least := reservoirWalkLeast Q guard shifts
  let trace := auxiliaryTrace guard lead shifts
  let tail := straightRun Q least 19
  let headRun := straightRun Q lead 49
  have hTrace := auxiliary_trace_disjoint hGuard lead shifts hShifts
  change trace.Nodup ∧ finish ≤ lead ∧ ∀ t ∈ trace, finish ≤ t ∧ t < lead at hTrace
  have hTail := straightRun_interior hQ least 19
  rw [show (straightRun Q least 19).target = finish from reservoirWalkTail_target Q guard shifts] at hTail
  have hHead := straightRun_interior hQ lead 49
  have hLow : least < finish := sub_lt_self _ (mul_pos (by decide : 0 < (20 : ℤ)) hQ)
  have hTailTrace : (tail.interior ++ trace).Nodup := List.nodup_append.mpr ⟨hTail.1, hTrace.1, by
    intro a ha b hb he
    have hA := (hTail.2 a ha).2
    have hB := (hTrace.2.2 b hb).1
    omega⟩
  have hMid (x : ℤ) (hx : x ∈ tail.interior ++ trace) : least < x ∧ x < lead := by
    rcases List.mem_append.mp hx with h | h
    · have hx' := hTail.2 x h
      exact ⟨hx'.1, hx'.2.trans_le hTrace.2.1⟩
    · have hx' := hTrace.2.2 x h
      exact ⟨hLow.trans_le hx'.1, hx'.2⟩
  have hRight : (lead :: headRun.interior).Nodup :=
    List.nodup_cons.mpr ⟨fun h => (lt_irrefl _ (hHead.2 _ h).1), hHead.1⟩
  have hHeadLo (x : ℤ) (hx : x ∈ lead :: headRun.interior) : lead ≤ x := by
    rcases List.mem_cons.mp hx with rfl | hm
    · exact le_rfl
    · exact (hHead.2 x hm).1.le
  have hSites : (reservoirWalkSites Q guard shifts).Nodup := by
    exact List.nodup_append.mpr ⟨hTailTrace, hRight, fun a ha b hb he =>
      (not_lt_of_ge (hHeadLo b hb)) (he ▸ (hMid a ha).2)⟩
  have hBounds (x : ℤ) (hx : x ∈ reservoirWalkSites Q guard shifts) : least < x ∧
      (x ≤ lead ∨ ∃ i : ℕ, 1 ≤ i ∧ i < 50 ∧ x = -(i : ℤ) * Q) := by
    rcases List.mem_append.mp hx with hm | hr
    · exact ⟨(hMid x hm).1, Or.inl (hMid x hm).2.le⟩
    · have hxLow := (hLow.trans_le hTrace.2.1).trans_le (hHeadLo x hr)
      refine ⟨hxLow, ?_⟩
      rcases List.mem_cons.mp hr with rfl | hp
      · exact Or.inl le_rfl
      · obtain ⟨j, hJ, hMax, he⟩ := straightRun_interior_sites Q lead 49 x hp
        refine Or.inr ⟨50 - j, by omega, by omega, ?_⟩
        rw [he, Nat.cast_sub (show j ≤ 50 by omega)]
        dsimp [lead]
        push_cast
        ring
  exact ⟨List.nodup_cons.mpr ⟨fun h => (lt_irrefl _ (hBounds least h).1), hSites⟩, hBounds⟩

theorem reservoirWalkBlock_indices {Q guard : ℤ} (hGuard : 0 < guard) (shifts : List ℤ)
    (hShifts : ∀ d ∈ shifts, AllowedShift guard d) :
    let entries := auxiliaryEntries guard (-50 * Q) shifts
    let block := fun i : Fin entries.length => walkBlock guard entries[i.val].1 entries[i.val].2
    Function.Injective (fun i => (block i).source) ∧ Function.Injective (fun i => (block i).target) ∧
    ∀ i, let b := block i
      (b.source ∈ reservoirWalkSites Q guard shifts ∧ b.target ∈ reservoirWalkSites Q guard shifts) ∧
        reservoirWalkLeast Q guard shifts + 20 * Q ≤ b.source ∧
        reservoirWalkLeast Q guard shifts + 20 * Q ≤ b.target ∧ b.source ≤ -50 * Q ∧ b.target ≤ -50 * Q := by
  intro entries block
  have hBlocks := auxiliary_blocks_disjoint hGuard (-50 * Q) shifts hShifts
  rw [← auxiliaryEntries_blocks] at hBlocks
  have hEntry := auxiliaryEntries_distinct hGuard (-50 * Q) shifts hShifts
  have hInjective (pick : AuxiliaryBlock → ℤ) (hPick : ((entries.map (fun e => walkBlock guard e.1 e.2)).map pick).Nodup) :
      Function.Injective (fun i => pick (block i)) := by
    intro i j he
    have hI : i.val < ((entries.map (fun e => walkBlock guard e.1 e.2)).map pick).length := by simpa
    have hJ : j.val < ((entries.map (fun e => walkBlock guard e.1 e.2)).map pick).length := by simpa
    apply Fin.ext
    exact hPick.getElem_inj_iff.mp (show ((entries.map (fun e => walkBlock guard e.1 e.2)).map pick)[i.val]'hI =
      ((entries.map (fun e => walkBlock guard e.1 e.2)).map pick)[j.val]'hJ from by simpa [block] using he)
  refine ⟨hInjective _ hBlocks.1, hInjective _ hBlocks.2.1, ?_⟩
  intro i b
  let e := entries[i.val]
  have he : e ∈ entries := List.getElem_mem _
  have hRaw := auxiliaryEntries_endpoints guard (-50 * Q) shifts e he
  have hInto (x : ℤ) (hx : x ∈ (-50 * Q) :: auxiliaryTrace guard (-50 * Q) shifts) :
      x ∈ reservoirWalkSites Q guard shifts := by
    rcases List.mem_cons.mp hx with rfl | hx
    · exact List.mem_append_right _ (List.mem_cons_self ..)
    · exact List.mem_append_left _ (List.mem_append_right _ hx)
  have hAt := hEntry.2 e he
  have hBlock := walkBlock_spec (current := e.1) hGuard (hShifts _ (by
    rw [← auxiliaryEntries_shifts guard (-50 * Q) shifts]
    exact List.mem_map.mpr ⟨e, he, rfl⟩))
  change b.source ∈ (-50 * Q) :: auxiliaryTrace guard (-50 * Q) shifts ∧
    b.target ∈ (-50 * Q) :: auxiliaryTrace guard (-50 * Q) shifts at hRaw
  change e.1 ≤ -50 * Q ∧ walkFinish guard (-50 * Q) shifts ≤ b.low ∧ b.source ≤ -50 * Q ∧ b.target < -50 * Q at hAt
  have hLow : walkFinish guard (-50 * Q) shifts ≤ b.source ∧ walkFinish guard (-50 * Q) shifts ≤ b.target :=
    ⟨hAt.2.1.trans hBlock.2.1.le, hAt.2.1.trans hBlock.2.2.1⟩
  refine ⟨⟨hInto _ hRaw.1, hInto _ hRaw.2⟩, ?_, ?_, hAt.2.2.1, hAt.2.2.2.le⟩
  · simpa [reservoirWalkLeast, sub_add_cancel] using hLow.1
  · simpa [reservoirWalkLeast, sub_add_cancel] using hLow.2

end HarmoniousTrees.Compact
