module

public import HarmoniousTrees.Compact.RestoreGap
public import HarmoniousTrees.Compact.StageRunner
public import HarmoniousTrees.Compact.ArrowPatch
public import HarmoniousTrees.Compact.GraphClosingRound

@[expose] public section

/-! A long trunk gap is ready for the same bounded stage runner as
the closing rounds. -/

namespace HarmoniousTrees.Compact.StageBatch

variable {V : Type*} [DecidableEq V] {parent : V → V} {root : V}

def longGap (middle : List V) (lower : V) : StageBatch V :=
  ⟨middle.toFinset,∅,{lower}⟩

theorem longGap_installable (base : PartialRows parent root)
    {p q : V} (middle : List V) (hMiddle : middle.Nodup)
    (hP : p ∈ base.used) (hQ : q ∈ base.used)
    (hP₀ : base.value p ≠ 0) (hQ₀ : base.value q ≠ 0)
    (hPath : (p :: middle ++ [q]).IsChain (fun u v => parent v = u))
    (hLen : 53 ≤ middle.length+1) (ambient : Finset V) (hInside : middle.toFinset ⊆ ambient)
    (C missing : ℤ)
    (hC : 140000*((2*ambient.card+2 : ℕ) : ℤ)+6*(|base.value p|+|base.value q|) ≤ C) :
    (longGap middle q).Installable base ambient C missing := by
  intro P hKeep hAmbient hReady hOld
  have hPv := hKeep p hP
  have hQv := hKeep q hQ
  have hQTemp : q ∈ P.temporary := hReady.2 (Finset.mem_singleton_self _)
  have hFresh (v : V) (hv : v ∈ middle) : v ∉ P.used :=
    hReady.1 v (Finset.mem_union_left _ (List.mem_toFinset.mpr hv))
  obtain ⟨Q,hKeys,hRestore,hNewTemp,hB,hBound⟩ := P.exists_restore_gap middle hMiddle hFresh hPv.1 hQTemp
    (hPv.2.symm ▸ hP₀) (hQv.2.symm ▸ hQ₀) hPath hLen hOld
  have hOldCount : (P.rows.map Prod.snd).toFinset.card ≤ ambient.card := by
    have h : (P.rows.map Prod.fst).toFinset ⊆ ambient := fun _ h => hAmbient _ (List.mem_toFinset.mp h)
    rw [List.toFinset_card_of_nodup P.values_nodup,List.length_map]
    simpa only [List.toFinset_card_of_nodup P.keys_nodup,List.length_map] using Finset.card_le_card h
  have hMiddleCount : middle.length ≤ ambient.card := by
    simpa only [List.toFinset_card_of_nodup hMiddle] using Finset.card_le_card hInside
  refine ⟨Q,⟨?_,?_,hRestore,hNewTemp,hB,?_⟩⟩
  · change middle.toFinset ⊆ _
    rw [hKeys]
  · change _ ⊆ middle.toFinset ∪ ∅
    simp [hKeys]
  · intro a ha
    have h := hBound a ha
    rw [hPv.2,hQv.2] at h
    refine h.trans (le_trans ?_ hC)
    apply add_le_add _ le_rfl
    apply mul_le_mul_of_nonneg_left _ (by decide)
    exact_mod_cast (show (P.rows.map Prod.snd).toFinset.card+middle.length+1+1 ≤
      2*ambient.card+2 by omega)

theorem longGap_from_root_installable (base : PartialRows parent root)
    {first q : V} (middle : List V) (hMiddle : (first :: middle).Nodup)
    (hQ : q ∈ base.used) (hQ₀ : base.value q ≠ 0) (hFirst : parent first = root)
    (hPath : (first :: middle ++ [q]).IsChain (fun u v => parent v = u))
    (hLen : 53 ≤ middle.length+1) (ambient : Finset V)
    (hInside : (first :: middle).toFinset ⊆ ambient) (C missing : ℤ)
    (hC : 140000*((2*ambient.card+2 : ℕ) : ℤ)+
      6*(((ambient.card+1 : ℕ):ℤ)+|base.value q|) ≤ C) :
    (longGap (first :: middle) q).Installable base ambient C missing := by
  intro P hKeep hAmbient hReady hOld
  have hOldCount : (P.rows.map Prod.snd).toFinset.card ≤ ambient.card := by
    have h : (P.rows.map Prod.fst).toFinset ⊆ ambient := fun _ h => hAmbient _ (List.mem_toFinset.mp h)
    rw [List.toFinset_card_of_nodup P.values_nodup,List.length_map]
    simpa only [List.toFinset_card_of_nodup P.keys_nodup,List.length_map] using Finset.card_le_card h
  obtain ⟨x,hX,hXBound,hFreshX⟩ := exists_fresh_positive (P.rows.map Prod.snd).toFinset
    (N := ambient.card+1) (by omega)
  have hFresh : first ∉ P.used := hReady.1 _ (Finset.mem_union_left _
    (List.mem_toFinset.mpr List.mem_cons_self))
  obtain ⟨Q,hKeys,hRows,hRestore,hTemp,hCols⟩ := P.exists_arrow_patch [first] (by simp)
    (by simpa using hFresh) (by simpa [hFirst] using P.root_used) [(x,x)]
    (by simp [hFirst,P.root_value]) (by simp) (by simpa only [List.map_cons,List.map_nil,List.mem_singleton,
      forall_eq,List.mem_toFinset] using hFreshX)
  have hForward : Q.Transfer [] [] := Q.arrow_transfer [(x,x)] hRestore hRows hCols (by simp)
  have hActualKeys : Q.newRows.map Prod.fst = [first] := List.perm_singleton.mp hKeys
  have hxValue : Q.apply.value first = x := by
    have hxKey : first ∈ Q.newRows.map Prod.fst := hActualKeys.symm ▸ List.mem_cons_self
    obtain ⟨⟨u,a⟩,ha,hU⟩ := List.mem_map.mp hxKey
    have hA : a ∈ Q.newRows.map Prod.snd := List.mem_map_of_mem ha
    change Q.newRows.map Prod.snd = [x] at hRows
    rw [hRows] at hA
    have he : a = x := List.mem_singleton.mp hA
    subst a
    change u = first at hU
    subst u
    exact Q.value_added _ _ ha
  have hUse : Q.apply.used = P.used ++ [first] := by rw [Q.used_append,hActualKeys]
  have hNewAmbient (v : V) (hv : v ∈ Q.apply.used) : v ∈ ambient := by
    rw [hUse,List.mem_append] at hv
    rcases hv with hv|hv
    · exact hAmbient v hv
    · exact hInside (List.mem_toFinset.mpr (List.mem_cons.mpr (Or.inl (List.mem_singleton.mp hv))))
  have hqP := (hKeep q hQ).1
  have hqQ : q ∈ Q.apply.used := by rw [hUse]; exact List.mem_append_left _ hqP
  have hqVal := (Q.value_kept q hqP).trans (hKeep q hQ).2
  have hFirstUsed : first ∈ Q.apply.used := by rw [hUse]; simp
  have hLimit : 140000*((2*ambient.card+2 : ℕ) : ℤ)+
      6*(|Q.apply.value first|+|Q.apply.value q|) ≤ C := by
    rw [hxValue,hqVal,abs_of_pos hX]
    linarith
  have hMid : middle.toFinset ⊆ ambient := fun v hv => hInside
    (List.mem_toFinset.mpr (List.mem_cons_of_mem _ (List.mem_toFinset.mp hv)))
  have hJob := longGap_installable Q.apply middle (List.nodup_cons.mp hMiddle).2 hFirstUsed hqQ
    (hxValue.symm ▸ hX.ne') (hqVal.symm ▸ hQ₀) hPath hLen ambient hMid C missing hLimit
  have hReady' : (longGap middle q).Ready Q.apply := by
    refine ⟨?_,?_⟩
    · intro v hv
      have hV : v ∈ middle := List.mem_toFinset.mp (by simpa [longGap,footprint] using hv)
      rw [hUse,List.mem_append]
      refine not_or_intro (hReady.1 v (Finset.mem_union_left _
        (List.mem_toFinset.mpr (List.mem_cons_of_mem _ hV)))) ?_
      rintro hv
      exact (List.nodup_cons.mp hMiddle).1 ((List.mem_singleton.mp hv) ▸ hV)
    · intro v hv
      change v ∈ (P.temporary \ Q.restore) ∪ Q.newTemporary
      rw [hRestore,hTemp,Finset.sdiff_empty,Finset.union_empty]
      exact hReady.2 hv
  obtain ⟨R,hR⟩ := hJob Q.apply (RoundPiece.Keeps.refl _) hNewAmbient hReady'
    (hForward.balance hOld (by rfl))
  refine ⟨Q.compose R,⟨?_,?_,?_,?_,?_,?_⟩⟩
  · change (first::middle).toFinset ⊆ ((Q.newRows ++ R.newRows).map Prod.fst).toFinset
    rw [List.map_append,List.toFinset_append,hActualKeys]
    intro v hv
    rcases List.mem_cons.mp (List.mem_toFinset.mp hv) with rfl|hv
    · exact Finset.mem_union_left _ (List.mem_toFinset.mpr List.mem_cons_self)
    · exact Finset.mem_union_right _ (hR.required (List.mem_toFinset.mpr hv))
  · change ((Q.newRows ++ R.newRows).map Prod.fst).toFinset ⊆ (first::middle).toFinset ∪ ∅
    rw [List.map_append,List.toFinset_append,hActualKeys,Finset.union_empty]
    have h := hR.footprint
    simp only [longGap,footprint,Finset.union_empty] at h
    intro v hv
    rcases Finset.mem_union.mp hv with hv|hv
    · rcases List.mem_singleton.mp (List.mem_toFinset.mp hv) with rfl
      exact List.mem_toFinset.mpr List.mem_cons_self
    · exact List.mem_toFinset.mpr (List.mem_cons_of_mem _ (List.mem_toFinset.mp (h hv)))
  · change Q.restore ∪ (R.restore ∩ P.temporary) = {q}
    rw [hRestore,hR.restore,Finset.empty_union]
    exact Finset.inter_eq_left.mpr hReady.2
  · change (Q.newTemporary \ R.restore) ∪ R.newTemporary = ∅
    simp [hTemp,hR.no_temp]
  · rw [PartialRows.Patch.compose_apply]
    exact hR.balanced
  · intro a ha
    change a ∈ (Q.newRows ++ R.newRows).map Prod.snd at ha
    rw [List.map_append,List.mem_append] at ha
    rcases ha with ha|ha
    · change Q.newRows.map Prod.snd = [x] at hRows
      rw [hRows] at ha
      rcases List.mem_singleton.mp ha with rfl
      rw [abs_of_pos hX]
      linarith [abs_nonneg (base.value q),show 0 ≤ ((2*ambient.card+2 : ℕ):ℤ) by positivity]
    · exact hR.magnitude a ha

end HarmoniousTrees.Compact.StageBatch
