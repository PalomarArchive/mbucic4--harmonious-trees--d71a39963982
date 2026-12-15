module

public import HarmoniousTrees.Compact.PreparedRepair
public import HarmoniousTrees.Compact.RepairPathPiece
public import HarmoniousTrees.Compact.IntervalPlaces

@[expose] public section

/-! Repair one request using the two middle edges of the reserved windows,
then fill the four neutral bridges to restore their actual paths. -/

namespace HarmoniousTrees.Compact

variable {V : Type*} [DecidableEq V] {parent : V → V} {root : V}

namespace PathPlace

def bridgeKeys (P : PathPlace parent) : List V := P.middleVertices 1 ++ P.middleVertices 13

def windowSites (P : PathPlace parent) : Finset V := Finset.univ.image P.vertex

theorem atPos_mem (P : PathPlace parent) (i : ℕ) : P.atPos i ∈ P.windowSites :=
  Finset.mem_image_of_mem _ (Finset.mem_univ _)

theorem atPos_ne (P : PathPlace parent) {i j : ℕ} (hi : i < 25) (hj : j < 25) (h : i ≠ j) :
    P.atPos i ≠ P.atPos j := by
  intro he
  exact h (by simpa [Nat.mod_eq_of_lt hi,Nat.mod_eq_of_lt hj] using congrArg Fin.val (P.injective he))

theorem bridgeKeys_pos (P : PathPlace parent) {v : V} (hv : v ∈ P.bridgeKeys) :
    ∃ i, (2 ≤ i ∧ i ≤ 11 ∨ 14 ≤ i ∧ i ≤ 23) ∧ v = P.atPos i := by
  rcases List.mem_append.mp hv with h|h
  · obtain ⟨i,hi,rfl⟩ := List.mem_map.mp h
    have ht := List.mem_range.mp hi
    exact ⟨1+i+1,Or.inl ⟨by omega,by omega⟩,rfl⟩
  · obtain ⟨i,hi,rfl⟩ := List.mem_map.mp h
    have ht := List.mem_range.mp hi
    exact ⟨13+i+1,Or.inr ⟨by omega,by omega⟩,rfl⟩

theorem bridgeKeys_nodup (P : PathPlace parent) : P.bridgeKeys.Nodup := by
  have hUnique {s : ℕ} (hs : s+10 < 25) : (P.middleVertices s).Nodup := by
    apply List.Nodup.map_on _ List.nodup_range
    intro i hi j hj he
    have hi' := List.mem_range.mp hi
    have hj' := List.mem_range.mp hj
    by_contra h
    exact P.atPos_ne (by omega) (by omega) (show s+i+1 ≠ s+j+1 by omega) he
  apply List.nodup_append.mpr
  refine ⟨hUnique (by decide),hUnique (by decide),?_⟩
  intro a ha b hb he
  obtain ⟨i,hi,rfl⟩ := List.mem_map.mp ha
  obtain ⟨j,hj,rfl⟩ := List.mem_map.mp hb
  have hi' := List.mem_range.mp hi
  have hj' := List.mem_range.mp hj
  exact P.atPos_ne (by omega) (by omega) (show 1+i+1 ≠ 13+j+1 by omega) he

end PathPlace

namespace RepairClaim

variable {base : PartialRows parent root} (claim : RepairClaim base)

def pathTask (L R : PathPlace parent) : RepairTask V :=
  ⟨⟨([L.atPos 12,R.atPos 12,L.atPos 13,R.atPos 13] ++ L.bridgeKeys ++ R.bridgeKeys).toFinset,
    ∅,claim.edges ∪ {L.atPos 24,R.atPos 24}⟩,claim.output⟩

private theorem path_window_disjoint {L R : PathPlace parent} (h : Disjoint L.windowSites R.windowSites)
    (a b : ℕ) : L.atPos a ≠ R.atPos b :=
  fun he => Finset.disjoint_left.mp h (L.atPos_mem a) (he ▸ R.atPos_mem b)

private theorem rows_le_ambient (P : PartialRows parent root)
    (ambient : Finset V) (hAmbient : ∀ v ∈ P.used, v ∈ ambient) :
    (P.rows.map Prod.snd).toFinset.card ≤ ambient.card := by
  have h : (P.rows.map Prod.fst).toFinset ⊆ ambient := fun _ hm => hAmbient _ (List.mem_toFinset.mp hm)
  rw [List.toFinset_card_of_nodup P.values_nodup,List.length_map]
  simpa only [List.toFinset_card_of_nodup P.keys_nodup,List.length_map] using Finset.card_le_card h

theorem pathTask_installable (L R : PathPlace parent)
    (hDis : Disjoint L.windowSites R.windowSites) (hLower : Disjoint claim.edges {L.atPos 24,R.atPos 24})
    (hUpL : L.atPos 1 ∈ base.used) (hUpR : R.atPos 1 ∈ base.used)
    (hUpL₀ : L.atPos 1 ≠ root) (hUpR₀ : R.atPos 1 ≠ root)
    (ambient : Finset V) (reserve : Finset ℤ) (C missing E F : ℤ)
    (hCen : (6*(4+ambient.card+reserve.card)+1 : ℕ) + |claim.output|+|claim.input| ≤ E)
    (hEnds : |base.value (L.atPos 1)|+|base.value (L.atPos 24)| ≤ F ∧
      |base.value (R.atPos 1)|+|base.value (R.atPos 24)| ≤ F)
    (hLowL : L.atPos 24 ∈ base.used) (hLowR : R.atPos 24 ∈ base.used)
    (hFinal : E ≤ C ∧ 5*((20*(64+ambient.card+reserve.card)+1 : ℕ):ℤ)+6*(F+2*E) ≤ C) :
    (claim.pathTask L R).Installable base ambient reserve C missing := by
  intro P hKeep hAmbient hReady hBal
  let A := claim.pathTask L R
  let centers := [L.atPos 12,R.atPos 12,L.atPos 13,R.atPos 13]
  let lo : Finset V := {L.atPos 24,R.atPos 24}
  have hReadyKeys (v : V) (hv : v ∈ centers ++ L.bridgeKeys ++ R.bridgeKeys) : v ∉ P.used :=
    hReady.1.1 v (Finset.mem_union_left _ (List.mem_toFinset.mpr hv))
  have hCenterN : centers.Nodup := by
    simp [centers,path_window_disjoint hDis,(path_window_disjoint hDis _ _).symm,
      L.atPos_ne (i := 12) (j := 13) (by decide) (by decide) (by decide),
      R.atPos_ne (i := 12) (j := 13) (by decide) (by decide) (by decide)]
  let U := FreePacket.real P (L.atPos 12) (L.atPos 13) (hReadyKeys _ (by simp [centers]))
    (L.atPos_ne (by decide) (by decide) (by decide)) L.bare_middle_edge
  let W := FreePacket.real P (R.atPos 12) (R.atPos 13) (hReadyKeys _ (by simp [centers]))
    (R.atPos_ne (by decide) (by decide) (by decide)) R.bare_middle_edge
  have hChart : U.rows.map Prod.fst ++ W.rows.map Prod.fst ++ [U.spare,W.spare] = centers := rfl
  have hRequest : claim.edges ⊆ P.temporary := fun _ h => hReady.1.2 (Finset.mem_union_left _ h)
  have hLow : lo ⊆ P.temporary := fun _ h => hReady.1.2 (Finset.mem_union_right _ h)
  have hY : claim.output ∉ P.rows.map Prod.snd := hReady.2
  have hY₀ : claim.output ≠ 0 := fun h => hY (h.symm ▸
    (P.root_value ▸ P.value_mem_rows P.root_used))
  obtain ⟨Q,hKeys,hQR,hQT,hQB,hQProtect,hQBound⟩ :=
    FreePacket.exists_packet_repair_bundle P U W claim.edges hRequest
      (fun v hv => (hKeep _ (claim.parents _ hv)).1)
      ⟨hReadyKeys _ (by simp [centers,U,FreePacket.real]),hReadyKeys _ (by simp [centers,W,FreePacket.real])⟩
      (hChart.symm ▸ hCenterN) claim.output claim.input hReady.2 (by simpa [U,FreePacket.real] using hY₀)
      (claim.replacement_kept P hKeep hRequest) reserve hBal
  rw [hChart] at hKeys
  have hTemp : Q.newTemporary = {L.atPos 12,R.atPos 12} := by
    rw [hQT]
    ext x
    simp [U,W,FreePacket.real]
  have hOldCount := rows_le_ambient P ambient hAmbient
  have hCap : FreePacket.repairBound P U W reserve claim.output claim.input ≤ E := by
    have hh : (insert claim.output ((P.rows.map Prod.snd).toFinset ∪ reserve)).card ≤
        ambient.card+reserve.card+1 := by
      have h₁ := Finset.card_insert_le claim.output ((P.rows.map Prod.snd).toFinset ∪ reserve)
      have h₂ := Finset.card_union_le (P.rows.map Prod.snd).toFinset reserve
      omega
    change ((2*((insert claim.output ({0} : Finset ℤ)).card+1)*
      ((insert claim.output ({0} : Finset ℤ)).card+1+
        (insert claim.output ((P.rows.map Prod.snd).toFinset ∪ reserve)).card)+1 : ℕ):ℤ) +
        |claim.output|+|claim.input|+0+0 ≤ _
    rw [Finset.card_insert_of_notMem (by simpa using hY₀),Finset.card_singleton]
    push_cast at hCen ⊢
    linarith [show ((insert claim.output ((P.rows.map Prod.snd).toFinset ∪ reserve)).card : ℤ) ≤
      (ambient.card : ℤ)+reserve.card+1 by exact_mod_cast hh]
  let B₁ := RoundPiece.repairBridges (L.middleVertices 1) (L.middleVertices 13) (L.atPos 12) (L.atPos 24)
  let B₂ := RoundPiece.repairBridges (R.middleVertices 1) (R.middleVertices 13) (R.atPos 12) (R.atPos 24)
  let extra := ambient ∪ centers.toFinset ∪ L.bridgeKeys.toFinset ∪ R.bridgeKeys.toFinset
  have hExtra : extra.card ≤ ambient.card+44 := by
    have h₁ := Finset.card_union_le ambient centers.toFinset
    have h₂ := Finset.card_union_le (ambient ∪ centers.toFinset) L.bridgeKeys.toFinset
    have h₃ := Finset.card_union_le (ambient ∪ centers.toFinset ∪ L.bridgeKeys.toFinset) R.bridgeKeys.toFinset
    have h₄ : centers.toFinset.card ≤ 4 := List.toFinset_card_le centers
    have h₅ : L.bridgeKeys.toFinset.card ≤ 20 := by
      simpa only [PathPlace.bridgeKeys,PathPlace.middleVertices,List.length_append,List.length_map,
        List.length_range,Nat.reduceAdd] using List.toFinset_card_le L.bridgeKeys
    have h₆ : R.bridgeKeys.toFinset.card ≤ 20 := by
      simpa only [PathPlace.bridgeKeys,PathPlace.middleVertices,List.length_append,List.length_map,
        List.length_range,Nat.reduceAdd] using List.toFinset_card_le R.bridgeKeys
    dsimp only [extra]
    omega
  have hCentUse (v : V) (hv : v ∈ centers) : v ∈ Q.apply.used := by
    rw [Q.used_append,hKeys]
    exact List.mem_append_right _ hv
  have hCentBound (v : V) (hv : v ∈ centers) : |Q.apply.value v| ≤ E := by
    obtain ⟨⟨w,y⟩,hw,hV⟩ := List.mem_map.mp (hKeys.symm ▸ hv)
    have hKey : w = v := hV
    subst w
    rw [Q.value_added _ _ hw]
    exact (hQBound y (List.mem_map_of_mem hw)).trans hCap
  have hCentNotRoot (v : V) (hv : v ∈ centers) : v ≠ root := by
    intro h
    exact hReadyKeys v (List.mem_append_left _ (List.mem_append_left _ hv)) (h.symm ▸ P.root_used)
  have hSide (T : PathPlace parent) (hPosT : ∀ v ∈ T.bridgeKeys, v ∉ Q.apply.used)
      (hA : T.atPos 1 ∈ base.used) (hA₀ : T.atPos 1 ≠ root)
      (hB : T.atPos 24 ∈ base.used) (hBL : T.atPos 24 ∈ lo)
      (hHead : T.atPos 12 ∈ centers) (hChild : T.atPos 13 ∈ centers)
      (hAHead : T.atPos 12 ∈ Q.newTemporary)
      (hEnd : |base.value (T.atPos 1)|+|base.value (T.atPos 24)| ≤ F) :
      let piece := RoundPiece.repairBridges (T.middleVertices 1) (T.middleVertices 13) (T.atPos 12) (T.atPos 24)
      piece.Ready Q.apply ∧ piece.Installable Q.apply extra reserve (fun a => |a| ≤ C) := by
    intro piece
    have hLTemp : T.atPos 24 ∈ Q.apply.temporary := by
      change T.atPos 24 ∈ (P.temporary \ Q.restore) ∪ Q.newTemporary
      exact Finset.mem_union_left _ (Finset.mem_sdiff.mpr ⟨hLow hBL,fun h =>
        Finset.disjoint_left.mp hLower (hQR ▸ h) hBL⟩)
    have hHeadTemp : T.atPos 12 ∈ Q.apply.temporary := Finset.mem_union_right _ hAHead
    have hUp := hKeep.extend Q _ hA
    have hLo := hKeep.extend Q _ hB
    have hLo₀ := (Q.apply.temporary_used _ hLTemp).2
    have hNe := T.atPos_ne (i := 24) (j := 12) (by decide) (by decide) (by decide)
    refine ⟨⟨fun v h => hPosT v (List.mem_toFinset.mp h),?_,fun z hz => (Finset.notMem_empty z hz).elim⟩,?_⟩
    · intro v hv
      simp only [piece,RoundPiece.repairBridges,Finset.mem_insert,Finset.mem_singleton] at hv
      exact hv.elim (fun h => h.symm ▸ hHeadTemp) (fun h => h.symm ▸ hLTemp)
    apply RoundPiece.repairBridges_installable Q.apply _ _ T.bridgeKeys_nodup
      (by simp [PathPlace.middleVertices]) (by simp [PathPlace.middleVertices])
      hUp.1 hLo.1 (hCentUse _ hHead) (hCentUse _ hChild) hNe
      (Q.apply.value_nonzero_of_ne_root hUp.1 hA₀) (Q.apply.value_nonzero_of_ne_root hLo.1 hLo₀)
      (Q.apply.value_nonzero_of_ne_root (hCentUse _ hHead) (hCentNotRoot _ hHead))
      (Q.apply.value_nonzero_of_ne_root (hCentUse _ hChild) (hCentNotRoot _ hChild))
      T.bare_first_gap T.bare_second_gap
    rw [hUp.2,hLo.2]
    have hSite : ((20*(20+extra.card+reserve.card)+1 : ℕ):ℤ) ≤
        ((20*(64+ambient.card+reserve.card)+1 : ℕ):ℤ) := by
      exact_mod_cast (show 20*(20+extra.card+reserve.card)+1 ≤ 20*(64+ambient.card+reserve.card)+1 by omega)
    linarith [hFinal.2,hCentBound _ hHead,hCentBound _ hChild,hEnd]
  have hBridgeFresh (T : PathPlace parent) (hT : T = L ∨ T = R) :
      ∀ v ∈ T.bridgeKeys, v ∉ Q.apply.used := by
    intro v hv
    obtain ⟨i,hi,rfl⟩ := T.bridgeKeys_pos hv
    have hOld : T.atPos i ∉ P.used := by
      apply hReadyKeys
      rcases hT with rfl|rfl
      · exact List.mem_append_left _ (List.mem_append_right _ hv)
      · exact List.mem_append_right _ hv
    rw [Q.used_append,hKeys,List.mem_append]
    refine not_or_intro hOld ?_
    have hSame12 := T.atPos_ne (i := i) (j := 12) (by omega) (by decide) (by omega)
    have hSame13 := T.atPos_ne (i := i) (j := 13) (by omega) (by decide) (by omega)
    rcases hT with rfl|rfl
    · simp [centers,hSame12,hSame13,path_window_disjoint hDis]
    · simp [centers,hSame12,hSame13,(path_window_disjoint hDis _ _).symm]
  obtain ⟨hB₁Ready,hB₁Inst⟩ := hSide L (hBridgeFresh L (Or.inl rfl)) hUpL hUpL₀ hLowL
    (Finset.mem_insert_self _ _) (by simp [centers]) (by simp [centers])
    (hTemp.symm ▸ Finset.mem_insert_self _ _) hEnds.1
  obtain ⟨hB₂Ready,hB₂Inst⟩ := hSide R (hBridgeFresh R (Or.inr rfl)) hUpR hUpR₀ hLowR
    (Finset.mem_insert_of_mem (Finset.mem_singleton_self _)) (by simp [centers]) (by simp [centers])
    (hTemp.symm ▸ Finset.mem_insert_of_mem (Finset.mem_singleton_self _)) hEnds.2
  have hIndependent : B₁.Independent B₂ := by
    refine ⟨Finset.disjoint_left.mpr ?_,Finset.disjoint_left.mpr ?_,by simp [B₁,B₂,RoundPiece.repairBridges]⟩
    · intro v hl hr
      obtain ⟨i,_,he⟩ := L.bridgeKeys_pos (List.mem_toFinset.mp hl)
      obtain ⟨j,_,hf⟩ := R.bridgeKeys_pos (List.mem_toFinset.mp hr)
      exact path_window_disjoint hDis i j (he.symm.trans hf)
    · intro v hl hr
      simp only [B₁,B₂,RoundPiece.repairBridges,Finset.mem_insert,Finset.mem_singleton] at hl hr
      rcases hl with rfl|rfl <;> rcases hr with h|h <;> exact path_window_disjoint hDis _ _ h
  have hAmbient' : ∀ v ∈ Q.apply.used, v ∈ extra := by
    intro v hv
    rw [Q.used_append,hKeys,List.mem_append] at hv
    rcases hv with hv|hv
    · exact Finset.mem_union_left _ (Finset.mem_union_left _ (Finset.mem_union_left _ (hAmbient v hv)))
    · exact Finset.mem_union_left _ (Finset.mem_union_left _ (Finset.mem_union_right _ (List.mem_toFinset.mpr hv)))
  obtain ⟨S,hS⟩ := RoundPiece.exists_glued_realization [B₁,B₂]
    (by simpa using hIndependent) Q.apply Q.apply (RoundPiece.Keeps.refl _) extra hAmbient'
    (by
      intro B hB
      simp only [List.mem_cons,List.not_mem_nil,or_false] at hB
      rcases hB with rfl|rfl
      · exact fun v hv => Finset.mem_union_left _ (Finset.mem_union_right _ hv)
      · exact Finset.subset_union_right)
    reserve (fun a => |a| ≤ C) (by
      intro B hB
      simp only [List.mem_cons,List.not_mem_nil,or_false] at hB
      rcases hB with rfl|rfl <;> exact Finset.empty_subset _)
    (by
      intro B hB
      simp only [List.mem_cons,List.not_mem_nil,or_false] at hB
      exact hB.elim (fun he => he.symm ▸ hB₁Ready) (fun he => he.symm ▸ hB₂Ready))
    (by
      intro B hB
      simp only [List.mem_cons,List.not_mem_nil,or_false] at hB
      exact hB.elim (fun e => e.symm ▸ hB₁Inst) (fun e => e.symm ▸ hB₂Inst))
  have hRest : S.restore = {L.atPos 12,L.atPos 24,R.atPos 12,R.atPos 24} := by
    rw [hS.restore]
    ext v
    simp only [RoundPiece.glue,B₁,B₂,RoundPiece.repairBridges,Finset.union_empty,Finset.mem_union,
      Finset.mem_insert,Finset.mem_singleton]
    tauto
  have hKeysS : (S.newRows.map Prod.fst).toFinset = L.bridgeKeys.toFinset ∪ R.bridgeKeys.toFinset := by
    rw [hS.keys]
    simp [RoundPiece.glue,B₁,B₂,RoundPiece.repairBridges,PathPlace.bridgeKeys]
  have hRestore : S.restore ∩ P.temporary = lo := by
    rw [hRest]
    ext v
    constructor
    · rintro hv
      obtain ⟨hv,ht⟩ := Finset.mem_inter.mp hv
      have hOld := (P.temporary_used _ ht).1
      simp only [Finset.mem_insert,Finset.mem_singleton] at hv
      rcases hv with rfl|rfl|rfl|rfl
      · exact (hReadyKeys _ (by simp [centers]) hOld).elim
      · exact Finset.mem_insert_self _ _
      · exact (hReadyKeys _ (by simp [centers]) hOld).elim
      · exact Finset.mem_insert_of_mem (Finset.mem_singleton_self _)
    · intro hv
      apply Finset.mem_inter.mpr
      refine ⟨?_,hLow hv⟩
      simp only [lo,Finset.mem_insert,Finset.mem_singleton] at hv ⊢
      tauto
  have hNone : Q.newTemporary ⊆ S.restore := by
    rw [hTemp,hRest]
    intro v hv
    simp only [Finset.mem_insert,Finset.mem_singleton] at hv ⊢
    tauto
  have hQAll : ((Q.compose S).newRows.map Prod.fst).toFinset = A.support.required := by
    change ((Q.newRows ++ S.newRows).map Prod.fst).toFinset =
      (centers ++ L.bridgeKeys ++ R.bridgeKeys).toFinset
    rw [List.map_append,List.toFinset_append,hKeys,hKeysS,List.toFinset_append,List.toFinset_append,
      Finset.union_assoc]
  refine ⟨Q.compose S,⟨hQAll.symm ▸ le_rfl,hQAll ▸ Finset.subset_union_left,?_,?_,?_,?_⟩,?_⟩
  · change Q.restore ∪ (S.restore ∩ P.temporary) = claim.edges ∪ lo
    rw [hQR,hRestore]
  · change (Q.newTemporary \ S.restore) ∪ S.newTemporary = _
    rw [hS.no_temp,Finset.union_empty,Finset.sdiff_eq_empty_iff_subset.mpr hNone]
  · rw [PartialRows.Patch.compose_apply]
    exact hS.transfer.balance hQB (by simp [RoundPiece.glue,B₁,B₂,RoundPiece.repairBridges])
  · intro a ha
    change a ∈ (Q.newRows ++ S.newRows).map Prod.snd at ha
    rw [List.map_append,List.mem_append] at ha
    exact ha.elim (fun h => ((hQBound _ h).trans hCap).trans hFinal.1) (hS.bound _)
  · intro a ha
    change a ∈ (Q.newRows ++ S.newRows).map Prod.snd at ha
    rw [List.map_append,List.mem_append] at ha
    rcases ha with h|h
    · by_cases hY : a = claim.output
      · exact Or.inl hY
      · exact Or.inr (hQProtect _ h hY)
    · have he := hS.fresh _ h
      exact Or.inr (by simpa [RoundPiece.glue,B₁,B₂,RoundPiece.repairBridges] using he)

end RepairClaim
end HarmoniousTrees.Compact
