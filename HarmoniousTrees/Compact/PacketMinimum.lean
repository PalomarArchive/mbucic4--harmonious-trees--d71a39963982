module

public import HarmoniousTrees.Compact.FreePacket

@[expose] public section

/-! The saved real or simulated zero-child packet supplies zero and makes
its spare child the strictly least missing label. -/

namespace HarmoniousTrees.Compact.FreePacket

variable {V : Type*} [DecidableEq V] {parent : V → V} {root : V}

theorem packet_makes_missing_minimum {P : PartialRows parent root} (F : FreePacket P)
    {x K : ℤ} (hx : 0 < x) (hxK : K < x)
    (hOld : ∀ y ∈ P.rows.map Prod.snd, |y| ≤ K)
    (hOffsets : ∀ y ∈ F.rows.map Prod.snd, K+|y| < x)
    (hSpare : F.spare ∉ P.used) (hP : P.Balanced 0) :
    ∃ Q : P.Patch,
      Q.restore = ∅ ∧ Q.newTemporary = F.temporary ∧ Q.apply.Balanced (-x) ∧
      Q.apply.value F.head = x ∧ Q.apply.value F.spare = -x ∧
      Q.newRows.map Prod.fst = F.rows.map Prod.fst ++ [F.spare] ∧
      Q.newRows.map Prod.snd = (F.rows.map Prod.snd).map (x+·) ++ [-x] ∧
      ∀ v ∈ Q.apply.used, v ≠ F.spare → -x < Q.apply.value v := by
  let L := F.translated x
  let rows := L ++ [(F.spare,-x)]
  have hKeys : rows.map Prod.fst = F.rows.map Prod.fst ++ [F.spare] := by simp [rows,L]
  have hValues : rows.map Prod.snd = (F.rows.map Prod.snd).map (x+·) ++ [-x] := by simp [rows,L]
  have hK : 0 ≤ K := (abs_nonneg 0).trans (hOld 0 (by
    simpa only [P.root_value] using P.value_mem_rows P.root_used))
  have hNewHigh (o : ℤ) (ho : o ∈ F.rows.map Prod.snd) : K < x+o := by
    have hBound := hOffsets o ho
    have hAbs := (abs_le.mp (le_refl |o|)).1
    omega
  have hValN : (rows.map Prod.snd).Nodup := by
    rw [hValues]
    refine List.nodup_append.mpr ⟨F.offsets_nodup.map (fun _ _ => add_left_cancel),by simp,?_⟩
    intro v hv y hy he
    obtain ⟨o,ho,rfl⟩ := List.mem_map.mp hv
    have hy' : y = -x := List.mem_singleton.mp hy
    have hHigh := hNewHigh o ho
    omega
  have hValFresh (y : ℤ) (hy : y ∈ rows.map Prod.snd) : y ∉ P.rows.map Prod.snd := by
    intro hUsed
    have hh := abs_le.mp (hOld y hUsed)
    rw [hValues] at hy
    rcases List.mem_append.mp hy with h | h
    · obtain ⟨o,ho,rfl⟩ := List.mem_map.mp h
      exact (not_lt_of_ge hh.2) (hNewHigh o ho)
    · have he : y = -x := List.mem_singleton.mp h
      omega
  have hHead : F.head ∈ F.rows.map Prod.fst := List.mem_map.mpr ⟨_,F.head_row,rfl⟩
  let Q : P.Patch :=
    ⟨rows,∅,F.temporary,
      hKeys.symm ▸ List.nodup_append.mpr
        ⟨F.keys_nodup,by simp,fun a ha b hb he => F.spare_unused
          ((he.trans (List.mem_singleton.mp hb)) ▸ ha)⟩,
      hValN,fun v hv => by
        rw [hKeys] at hv
        rcases List.mem_append.mp hv with ht|ht
        · exact F.fresh v ht
        · exact (List.mem_singleton.mp ht).symm ▸ hSpare,
      hValFresh,Finset.empty_subset _,
      fun v hv => (Finset.notMem_empty v hv).elim,
      fun v hv => hKeys.symm ▸ List.mem_append_left _ (F.temporary_member v hv),
      fun v hv hn => by
        rw [hKeys] at hv ⊢
        rcases List.mem_append.mp hv with ht|ht
        · exact List.mem_append_left _ (F.parent_ready v ht hn)
        · rw [List.mem_singleton.mp ht,F.spare_parent]
          exact List.mem_append_right _ (List.mem_append_left _ hHead)⟩
  have hPacketRows : ∀ r ∈ F.translated x, r ∈ Q.newRows :=
    fun _ h => List.mem_append_left _ h
  have hNeutral := F.neutral_in_patch x Q hPacketRows (fun _ _ => Iff.rfl)
  have hHeadVal : Q.apply.value F.head = x :=
    Q.value_added _ _ (hPacketRows _ (F.translated_head x))
  have hSpareVal : Q.apply.value F.spare = -x :=
    Q.value_added _ _ (List.mem_append_right _ List.mem_cons_self)
  have hSpareTemp : F.spare ∉ Q.newTemporary :=
    fun h => F.spare_unused (F.temporary_member _ h)
  have hSpareColour : Q.apply.colour F.spare = 0 := by
    have hs : F.spare ∈ Q.newRows.map Prod.fst :=
      hKeys.symm ▸ List.mem_append_right _ List.mem_cons_self
    rw [Q.new_actual_colour hs hSpareTemp,F.spare_parent,hHeadVal,hSpareVal]
    omega
  have hRestore : Q.restoredChildren = [] := by simp [PartialRows.Patch.restoredChildren,Q]
  have hBalanced : Q.apply.Balanced (-x) := by
    apply Q.balance hP
    change (-x :: (Q.restoredChildren ++ rows.map Prod.fst).map Q.apply.colour).Perm
      (0 :: Q.restoredChildren.map P.colour ++ rows.map Prod.snd)
    simp only [hRestore,List.nil_append,List.map_nil,List.cons_append,hKeys,hValues,
      List.map_append,List.map_cons,hSpareColour]
    rw [← F.translated_labels]
    refine ((hNeutral.append_right [0]).cons (-x)).trans ?_
    apply List.perm_iff_count.mpr
    intro a
    simp only [List.count_cons,List.count_append,List.count_nil]
    omega
  refine ⟨Q,rfl,rfl,hBalanced,hHeadVal,hSpareVal,hKeys,hValues,?_⟩
  intro v hv hNe
  change v ∈ (P.rows ++ rows).map Prod.fst at hv
  rw [List.map_append,hKeys] at hv
  rcases List.mem_append.mp hv with hUsed|hNew
  · rw [Q.value_kept v hUsed]
    have hLow := (abs_le.mp (hOld _ (P.value_mem_rows hUsed))).1
    omega
  · rcases List.mem_append.mp hNew with hFresh|hSpare
    · obtain ⟨a,ha,he⟩ := List.mem_map.mp hFresh
      have hBound := hNewHigh a.2 (List.mem_map_of_mem ha)
      have hap : (v,x+a.2) ∈ F.translated x := List.mem_map.mpr ⟨a,ha,by simp [he]⟩
      rw [Q.value_added _ _ (hPacketRows _ hap)]
      omega
    · exact (hNe (List.mem_singleton.mp hSpare)).elim

theorem exists_packet_missing_minimum {P : PartialRows parent root} (F : FreePacket P)
    {K J : ℤ} (hK : 0 ≤ K) (hJ : 0 ≤ J)
    (hOld : ∀ y ∈ P.rows.map Prod.snd, |y| ≤ K)
    (hOff : ∀ y ∈ F.rows.map Prod.snd, |y| ≤ J)
    (hSpare : F.spare ∉ P.used) (hP : P.Balanced 0) :
    ∃ Q : P.Patch, Q.restore = ∅ ∧ Q.newTemporary = F.temporary ∧
      Q.apply.Balanced (-(K+J+1)) ∧ Q.newRows.map Prod.fst = F.rows.map Prod.fst ++ [F.spare] ∧
      ∀ a ∈ Q.apply.rows.map Prod.snd, -(K+J+1) ≤ a ∧ a ≤ K+2*J+1 := by
  let x := K+J+1
  have hx : 0 < x := by dsimp [x]; omega
  have hxK : K < x := by dsimp [x]; omega
  have hOffsets (y : ℤ) (hy : y ∈ F.rows.map Prod.snd) : K+|y| < x := by
    have := hOff y hy
    dsimp [x]
    omega
  obtain ⟨Q,hR,hT,hB,_,_,hKeys,hVals,_⟩ :=
    F.packet_makes_missing_minimum hx hxK hOld hOffsets hSpare hP
  refine ⟨Q,hR,hT,hB,hKeys,?_⟩
  intro a ha
  rw [Q.values_append,hVals] at ha
  rcases List.mem_append.mp ha with ha|ha
  · have h := abs_le.mp (hOld a ha)
    omega
  · rcases List.mem_append.mp ha with ha|ha
    · obtain ⟨o,ho,rfl⟩ := List.mem_map.mp ha
      have h := abs_le.mp (hOff o ho)
      dsimp [x]
      omega
    · rcases List.mem_singleton.mp ha with rfl
      dsimp [x]
      omega

end HarmoniousTrees.Compact.FreePacket
