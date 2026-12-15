module

public import HarmoniousTrees.Compact.PartialRows
public import HarmoniousTrees.Compact.PathRows
public import HarmoniousTrees.Compact.PatchTransfer

@[expose] public section

/-! Restore a temporary lower endpoint by filling the actual path above it. -/

namespace HarmoniousTrees.Compact

variable {V : Type*} [DecidableEq V] {parent : V → V} {root : V}

private theorem parent_mem_path (path : List V) (h : path.IsChain (fun u v => parent v = u))
    {v : V} (hv : v ∈ path.tail) : parent v ∈ path := by
  induction path with
  | nil => simp at hv
  | cons a tail ih =>
    cases tail with
    | nil => simp at hv
    | cons b tail =>
      obtain ⟨hab,hNext⟩ := List.isChain_cons_cons.mp h
      rcases List.mem_cons.mp hv with rfl | hv
      · exact List.mem_cons.mpr (Or.inl hab)
      · exact List.mem_cons_of_mem _ (ih hNext hv)

namespace PartialRows

variable (P : PartialRows parent root)

theorem restore_neutral_path_transfer {p q : V} (middle : List V) (hMiddle : middle.Nodup)
    (hFresh : ∀ v ∈ middle, v ∉ P.used) (hP : p ∈ P.used) (hQ : q ∈ P.temporary)
    (hPath : (p :: middle ++ [q]).IsChain (fun u v => parent v = u))
    {inside : List ℤ} (hLen : inside.length = middle.length) (hInsideN : inside.Nodup)
    (hInside : ∀ y ∈ inside, y ∉ P.rows.map Prod.snd)
    (hGap : NeutralGap (P.value p) (P.value q) inside) :
    ∃ Q : P.Patch, (Q.newRows.map Prod.fst = middle) ∧ (Q.newRows.map Prod.snd = inside) ∧
      (Q.restore = {q}) ∧ (Q.newTemporary = ∅) ∧ Q.Transfer [] [] := by
  classical
  have hQInfo := P.temporary_used q hQ
  let L := middle.zip inside
  have hLKey : L.map Prod.fst = middle := List.map_fst_zip hLen.ge
  have hLVals : L.map Prod.snd = inside := List.map_snd_zip hLen.le
  have hPath' : (p :: (middle ++ [q])).IsChain (fun u v => parent v = u) := by
    simpa only [List.cons_append] using hPath
  have hParent {v : V} (hv : v ∈ middle ++ [q]) :
      parent v ∈ P.used ++ middle := by
    have h := parent_mem_path (p :: (middle ++ [q])) hPath'
      (by simpa only [List.tail_cons] using hv)
    simp only [List.mem_cons,List.mem_append,List.not_mem_nil,or_false] at h
    rcases h with h|h|h
    · exact List.mem_append_left _ (h.symm ▸ hP)
    · exact List.mem_append_right _ h
    · exact List.mem_append_left _ (h.symm ▸ hQInfo.1)
  let Q : P.Patch :=
    ⟨L,{q},∅,hLKey.symm ▸ hMiddle,hLVals.symm ▸ hInsideN,
      fun v hv => hFresh v (hLKey ▸ hv),
      fun y hy => hInside y (hLVals ▸ hy),
      Finset.singleton_subset_iff.mpr hQ,
      fun v hv => by
        rw [hLKey]
        exact hParent (List.mem_append_right _ (by simpa using hv)),
      fun v hv => (Finset.notMem_empty v hv).elim,
      fun v hv _ => by
        rw [hLKey]
        exact hParent (List.mem_append_left _ (hLKey ▸ hv))⟩
  have hRestore : Q.restoredChildren = [q] := Q.restoredChildren_singleton rfl
  have hqColour : P.colour q = P.value q := by simp [colour,hQ]
  obtain ⟨_,_,_,hPathColour⟩ := append_path_rows P.rows p q middle inside
    P.keys_nodup hMiddle hLen hFresh hP hQInfo.1 hGap
  change (pathSums ((p :: middle ++ [q]).map Q.apply.value)).Perm
    (P.value q :: inside) at hPathColour
  rw [pathSums_actual_parents _ _ _ hPath] at hPathColour
  simp only [List.cons_append,List.tail_cons] at hPathColour
  have hNow (v : V) (hv : v ∈ q :: middle) :
      Q.apply.colour v = Q.apply.value (parent v)+Q.apply.value v := by
    have hT : v ∉ Q.apply.temporary := by
      rcases List.mem_cons.mp hv with rfl|hv
      · simp [Q,Patch.apply]
      · have hOld := hFresh v hv
        have hTmp : v ∉ P.temporary := fun h => hOld (P.temporary_used v h).1
        simp [Q,Patch.apply,hTmp]
    simp [colour,hT,add_comm]
  have hCols :
      ((q :: middle).map Q.apply.colour).Perm (P.value q :: inside) := by
    have he : (q :: middle).map Q.apply.colour =
      (q :: middle).map (fun v => Q.apply.value (parent v)+Q.apply.value v) :=
      List.map_congr_left hNow
    rw [he]
    exact ((List.perm_append_singleton q middle).symm.map _).trans hPathColour
  have hBalance : Q.Transfer [] [] := by
    simpa only [Patch.Transfer,Patch.support,hRestore,Q,hLKey,hLVals,hqColour,List.cons_append,
      List.nil_append,List.append_nil,List.singleton_append,List.map_cons,List.map_nil]
      using hCols
  exact ⟨Q,hLKey,hLVals,rfl,rfl,hBalance⟩

theorem restore_neutral_path {p q : V} (middle : List V) (hMiddle : middle.Nodup)
    (hFresh : ∀ v ∈ middle, v ∉ P.used) (hP : p ∈ P.used) (hQ : q ∈ P.temporary)
    (hPath : (p :: middle ++ [q]).IsChain (fun u v => parent v = u))
    {inside : List ℤ} (hLen : inside.length = middle.length) (hInsideN : inside.Nodup)
    (hInside : ∀ y ∈ inside, y ∉ P.rows.map Prod.snd)
    (hGap : NeutralGap (P.value p) (P.value q) inside)
    {missing : ℤ} (hBalanced : P.Balanced missing) :
    ∃ Q : P.Patch, (Q.newRows.map Prod.fst = middle) ∧ (Q.newRows.map Prod.snd = inside) ∧
      (Q.restore = {q}) ∧ (Q.newTemporary = ∅) ∧ Q.apply.Balanced missing := by
  obtain ⟨Q,hKeys,hValues,hRestore,hTemp,h⟩ :=
    P.restore_neutral_path_transfer middle hMiddle hFresh hP hQ hPath hLen hInsideN hInside hGap
  exact ⟨Q,hKeys,hValues,hRestore,hTemp,h.balance hBalanced (by rfl)⟩

theorem exists_restore_gap {p q : V} (middle : List V) (hMiddle : middle.Nodup)
    (hFresh : ∀ v ∈ middle, v ∉ P.used) (hP : p ∈ P.used) (hQ : q ∈ P.temporary)
    (hNonzeroP : P.value p ≠ 0) (hNonzeroQ : P.value q ≠ 0)
    (hPath : (p :: middle ++ [q]).IsChain (fun u v => parent v = u))
    (hLong : 53 ≤ middle.length+1) {missing : ℤ} (hBalanced : P.Balanced missing) :
    ∃ Q : P.Patch, (Q.newRows.map Prod.fst = middle) ∧
      (Q.restore = {q}) ∧ (Q.newTemporary = ∅) ∧ Q.apply.Balanced missing ∧
      ∀ y ∈ Q.newRows.map Prod.snd,
        |y| ≤ 140000 *
          ((((P.rows.map Prod.snd).toFinset.card+middle.length+1+1) : ℕ) : ℤ) +
          6*(|P.value p|+|P.value q|) := by
  let S := (P.rows.map Prod.snd).toFinset
  have hQInfo := P.temporary_used q hQ
  have hZero : 0 ∈ S := List.mem_toFinset.mpr (by
    simpa only [P.root_value] using P.value_mem_rows P.root_used)
  obtain ⟨inside,hLength,hInsideN,hInside,hGap⟩ := exists_long_neutral_gap S hLong hZero
    (List.mem_toFinset.mpr (P.value_mem_rows hP))
    (List.mem_toFinset.mpr (P.value_mem_rows hQInfo.1)) hNonzeroP hNonzeroQ
  have hLen : inside.length = middle.length := by omega
  obtain ⟨Q,hKey,hVal,hRestore,hTemp,hB⟩ :=
    P.restore_neutral_path middle hMiddle hFresh hP hQ hPath hLen hInsideN
      (fun y hy h => (hInside y hy).1 (List.mem_toFinset.mpr h)) hGap hBalanced
  exact ⟨Q,hKey,hRestore,hTemp,hB,fun y hy => (hInside y (hVal ▸ hy)).2⟩

theorem exists_restore_short_gap_transfer {p q : V} (middle : List V) (hMiddle : middle.Nodup)
    (hFresh : ∀ v ∈ middle, v ∉ P.used) (hP : p ∈ P.used) (hQ : q ∈ P.temporary)
    (hNonzeroP : P.value p ≠ 0) (hNonzeroQ : P.value q ≠ 0)
    (hPath : (p :: middle ++ [q]).IsChain (fun u v => parent v = u))
    (hShort : middle.length = 10) (protect : Finset ℤ) :
    ∃ Q : P.Patch, (Q.newRows.map Prod.fst = middle) ∧ (Q.restore = {q}) ∧
      (Q.newTemporary = ∅) ∧ Q.Transfer [] [] ∧
      ∀ y ∈ Q.newRows.map Prod.snd, y ∉ protect ∧
        |y| ≤ 5*((20*(10+(P.rows.map Prod.snd).toFinset.card+protect.card)+1 : ℕ) : ℤ) +
          6*(|P.value p|+|P.value q|) := by
  let S := (P.rows.map Prod.snd).toFinset ∪ protect
  let N := 20*(10+(P.rows.map Prod.snd).toFinset.card+protect.card)+1
  have hS : S.card ≤ (P.rows.map Prod.snd).toFinset.card+protect.card := Finset.card_union_le _ _
  let choices := Finset.Icc 1 (N:ℤ)
  have hCard : choices.card = N := positive_interval_card _
  obtain ⟨w,hw,hN,hSafe,hGap⟩ := exists_neutral_bridge (P.value p) (P.value q) hNonzeroP hNonzeroQ
    S choices (by rw [hCard]; dsimp [N]; omega)
  have hW : |w| ≤ (N:ℤ) := by
    have hh := Finset.mem_Icc.mp hw
    rw [abs_of_pos (by omega : 0 < w)]
    exact hh.2
  have hPBound : |P.value p| ≤ |P.value p|+|P.value q| := le_add_of_nonneg_right (abs_nonneg _)
  have hQBound : |P.value q| ≤ |P.value p|+|P.value q| := le_add_of_nonneg_left (abs_nonneg _)
  have hBridge : (bridgeInternal (P.value p) (P.value q) w).length = middle.length := hShort.symm
  obtain ⟨Q,hKey,hVal,hRestore,hTemp,hB⟩ :=
    P.restore_neutral_path_transfer middle hMiddle hFresh hP hQ hPath hBridge hN
      (fun y hy h => hSafe y hy (Finset.mem_union_left _ (List.mem_toFinset.mpr h))) hGap
  exact ⟨Q,hKey,hRestore,hTemp,hB,fun y hy =>
    ⟨fun h => hSafe y (hVal ▸ hy) (Finset.mem_union_right _ h),
      bridge_internal_abs_le hPBound hQBound hW (hVal ▸ hy)⟩⟩

theorem exists_restore_short_gap {p q : V} (middle : List V) (hMiddle : middle.Nodup)
    (hFresh : ∀ v ∈ middle, v ∉ P.used) (hP : p ∈ P.used) (hQ : q ∈ P.temporary)
    (hNonzeroP : P.value p ≠ 0) (hNonzeroQ : P.value q ≠ 0)
    (hPath : (p :: middle ++ [q]).IsChain (fun u v => parent v = u))
    (hShort : middle.length = 10) (protect : Finset ℤ)
    {missing : ℤ} (hBalanced : P.Balanced missing) :
    ∃ Q : P.Patch, (Q.newRows.map Prod.fst = middle) ∧ (Q.restore = {q}) ∧
      (Q.newTemporary = ∅) ∧ Q.apply.Balanced missing ∧
      ∀ y ∈ Q.newRows.map Prod.snd, y ∉ protect ∧
        |y| ≤ 5*((20*(10+(P.rows.map Prod.snd).toFinset.card+protect.card)+1 : ℕ) : ℤ) +
          6*(|P.value p|+|P.value q|) := by
  obtain ⟨Q,hKeys,hRestore,hTemp,h,hBounds⟩ := P.exists_restore_short_gap_transfer middle
    hMiddle hFresh hP hQ hNonzeroP hNonzeroQ hPath hShort protect
  exact ⟨Q,hKeys,hRestore,hTemp,h.balance hBalanced (by rfl),hBounds⟩

end PartialRows

end HarmoniousTrees.Compact
