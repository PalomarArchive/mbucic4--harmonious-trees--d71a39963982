module

public import HarmoniousTrees.Compact.PacketMinimum
public import HarmoniousTrees.Compact.RestoreGap
public import HarmoniousTrees.Compact.MissingBridge

@[expose] public section

/-! Finish the saved bare interval on its actual graph vertices. -/

namespace HarmoniousTrees.Compact.PartialRows

variable {V : Type*} [DecidableEq V] {parent : V → V} {root : V}

def savedRadius (P : PartialRows parent root) (K : ℤ) :=
  10*((20*(22+(P.rows.map Prod.snd).toFinset.card)+1:ℕ):ℤ)+6*K+K+1

theorem exists_saved_path_data (P : PartialRows parent root)
    {p q head spare : V} (left right : List V)
    (hKeys : ([head,spare] ++ left ++ right).Nodup)
    (hLeftLen : left.length = 10) (hRightLen : right.length = 10)
    (hNew : ∀ v ∈ [head,spare] ++ left ++ right, v ∉ P.used)
    (hp : p ∈ P.used) (hTemp : P.temporary = {q})
    (hp₀ : P.value p ≠ 0) (hq₀ : P.value q ≠ 0)
    (hEdge : parent spare = head)
    (hLeft : (p :: left ++ [head]).IsChain (fun a b => parent b = a))
    (hRight : (spare :: right ++ [q]).IsChain (fun a b => parent b = a))
    {K : ℤ} (hK : ∀ a ∈ P.rows.map Prod.snd, |a| ≤ K) (hP : P.Balanced 0) :
    ∃ R : PartialRows parent root, ∃ missing : ℤ, R.temporary = ∅ ∧ R.Balanced missing ∧
      (∀ v ∈ P.used, v ∈ R.used ∧ R.value v = P.value v) ∧ R.value spare = missing ∧
      (∀ v ∈ R.used, v ≠ spare → missing < R.value v) ∧
      R.used = P.used ++ ([head,spare] ++ left ++ right) ∧
      missing = -(2*P.savedRadius K) ∧
      ∀ a ∈ R.rows.map Prod.snd, missing ≤ a ∧ a ≤ 3*P.savedRadius K := by
  classical
  let S := (P.rows.map Prod.snd).toFinset
  let N := (20*(22+S.card)+1 : ℕ)
  let M := 10*(N:ℤ)+6*K+K+1
  let x := 2*M
  have hNegX : -x = -2*M := by dsimp [x]; ring
  have hN₀ : 0 ≤ (N:ℤ) := by positivity
  have hK₀ : 0 ≤ K := (abs_nonneg _).trans (hK _ (P.value_mem_rows hp))
  have hM : 10*(N:ℤ)+6*K < M := by dsimp [M]; omega
  have hx₀ : 0 < x := by dsimp [x,M]; omega
  have hxK : K < x := by dsimp [x,M]; omega
  have hqTemp : q ∈ P.temporary := hTemp.symm ▸ Finset.mem_singleton_self _
  have hq := (P.temporary_used q hqTemp).1
  have hHeadFresh : head ∉ P.used := hNew _ (by simp)
  have hSpareFresh : spare ∉ P.used := hNew _ (by simp)
  have hTwo := (List.nodup_append.mp (List.nodup_append.mp hKeys).1).1
  have hNe : spare ≠ head := by simpa [List.nodup_cons,ne_comm] using hTwo
  let F := FreePacket.real P head spare hHeadFresh hNe hEdge
  have hOff : ∀ o ∈ F.rows.map Prod.snd, K+|o| < x := by
    intro o ho
    have he : o = 0 := by simpa [F,FreePacket.real] using ho
    simpa [he] using hxK
  obtain ⟨Q₀,hQ₀R,hQ₀T,hB₀,hHead,hSpare,hKeys₀,hVals₀,hLeast₀⟩ :=
    F.packet_makes_missing_minimum hx₀ hxK hK hOff hSpareFresh hP
  change Q₀.apply.value head = x at hHead
  change Q₀.apply.value spare = -x at hSpare
  change Q₀.newRows.map Prod.fst = [head,spare] at hKeys₀
  have hVals₀' : Q₀.newRows.map Prod.snd = [x,-x] := by
    simpa [F,FreePacket.real] using hVals₀
  obtain ⟨ls,rs,hLs,hRs,hBothN,hSafe,hLGap,hRGap⟩ :=
    exists_missing_bridge_components S hp₀ hq₀ (hK _ (P.value_mem_rows hp))
      (hK _ (P.value_mem_rows hq)) hM
  have hQ₀Used : Q₀.apply.used = P.used ++ [head,spare] := by rw [Q₀.used_append,hKeys₀]
  have hQ₀Temp : Q₀.apply.temporary = {q,head} := by
    change (P.temporary \ Q₀.restore) ∪ Q₀.newTemporary = _
    rw [hTemp,hQ₀R,hQ₀T]
    simp [F,FreePacket.real]
  have hOldLeft (w : V) (hw : w ∈ left) : w ∉ Q₀.apply.used := by
    rw [hQ₀Used]
    intro h
    rcases List.mem_append.mp h with h|h
    · exact hNew w (List.mem_append_left _ (List.mem_append_right _ hw)) h
    · exact (List.nodup_append.mp (List.nodup_append.mp hKeys).1).2.2 w h w hw rfl
  have hFreshLeft (a : ℤ) (ha : a ∈ ls) : a ∉ Q₀.apply.rows.map Prod.snd := by
    rw [Q₀.values_append,hVals₀']
    intro h
    have hh := (hSafe a (List.mem_append_left _ ha)).1
    rcases List.mem_append.mp h with h|h
    · exact hh (Finset.mem_insert_of_mem (Finset.mem_insert_of_mem (List.mem_toFinset.mpr h)))
    · simp only [List.mem_cons,List.not_mem_nil,or_false] at h
      rcases h with rfl|rfl
      · exact hh (Finset.mem_insert_self _ _)
      · exact hh (by rw [hNegX]; exact Finset.mem_insert_of_mem (Finset.mem_insert_self _ _))
  have hpQ₀ : p ∈ Q₀.apply.used := by rw [hQ₀Used]; exact List.mem_append_left _ hp
  have hHeadTemp : head ∈ Q₀.apply.temporary := by rw [hQ₀Temp]; simp
  have hLGap' : NeutralGap (Q₀.apply.value p) (Q₀.apply.value head) ls := by
    rw [Q₀.value_kept p hp,hHead]
    exact hLGap
  obtain ⟨Q₁,hKeys₁,hVals₁,hQ₁R,hQ₁T,hB₁⟩ :=
    Q₀.apply.restore_neutral_path left (List.nodup_append.mp (List.nodup_append.mp hKeys).1).2.1
      hOldLeft hpQ₀ hHeadTemp hLeft (hLs.trans hLeftLen.symm) (List.nodup_append.mp hBothN).1
      hFreshLeft hLGap' hB₀
  have hQ₁Used : Q₁.apply.used = (P.used ++ [head,spare]) ++ left := by
    rw [Q₁.used_append,hQ₀Used,hKeys₁]
  have hqNe : q ≠ head := fun e => hHeadFresh (e ▸ hq)
  have hQ₁Temp : Q₁.apply.temporary = {q} := by
    change (Q₀.apply.temporary \ Q₁.restore) ∪ Q₁.newTemporary = _
    rw [hQ₀Temp,hQ₁R,hQ₁T]
    ext v
    simp only [Finset.union_empty,Finset.mem_sdiff,Finset.mem_insert,Finset.mem_singleton]
    exact ⟨fun h => h.1.resolve_right h.2,fun e => ⟨Or.inl e,fun h => hqNe (e.symm.trans h)⟩⟩
  have hOldRight (w : V) (hw : w ∈ right) : w ∉ Q₁.apply.used := by
    rw [hQ₁Used]
    intro h
    rcases List.mem_append.mp h with h|h
    · rcases List.mem_append.mp h with h|h
      · exact hNew w (List.mem_append_right _ hw) h
      · exact (List.nodup_append.mp hKeys).2.2 w (List.mem_append_left _ h) w hw rfl
    · exact (List.nodup_append.mp hKeys).2.2 w (List.mem_append_right _ h) w hw rfl
  have hFreshRight (a : ℤ) (ha : a ∈ rs) : a ∉ Q₁.apply.rows.map Prod.snd := by
    rw [Q₁.values_append,hVals₁]
    intro h
    rcases List.mem_append.mp h with h|h
    · rw [Q₀.values_append,hVals₀'] at h
      have hh := (hSafe a (List.mem_append_right _ ha)).1
      rcases List.mem_append.mp h with h|h
      · exact hh (Finset.mem_insert_of_mem (Finset.mem_insert_of_mem (List.mem_toFinset.mpr h)))
      · simp only [List.mem_cons,List.not_mem_nil,or_false] at h
        rcases h with rfl|rfl
        · exact hh (Finset.mem_insert_self _ _)
        · exact hh (by rw [hNegX]; exact Finset.mem_insert_of_mem (Finset.mem_insert_self _ _))
    · exact (List.nodup_append.mp hBothN).2.2 _ h _ ha rfl
  have hSpare₀ : spare ∈ Q₀.apply.used := by rw [hQ₀Used]; simp
  have hq₀Used : q ∈ Q₀.apply.used := by rw [hQ₀Used]; exact List.mem_append_left _ hq
  have hq₁Temp : q ∈ Q₁.apply.temporary := hQ₁Temp.symm ▸ Finset.mem_singleton_self _
  have hSpare₁ : spare ∈ Q₁.apply.used := by rw [hQ₁Used]; simp
  have hRGap' : NeutralGap (Q₁.apply.value spare) (Q₁.apply.value q) rs := by
    rw [Q₁.value_kept spare hSpare₀,hSpare,Q₁.value_kept q hq₀Used,Q₀.value_kept q hq,hNegX]
    exact hRGap
  obtain ⟨Q₂,hKeys₂,hVals₂,hQ₂R,hQ₂T,hB₂⟩ :=
    Q₁.apply.restore_neutral_path right (List.nodup_append.mp hKeys).2.1
      hOldRight hSpare₁ hq₁Temp hRight (hRs.trans hRightLen.symm)
      (List.nodup_append.mp hBothN).2.1 hFreshRight hRGap' hB₁
  have hUsed (v : V) (h : v ∈ P.used) : v ∈ Q₀.apply.used ∧ v ∈ Q₁.apply.used := by
    rw [hQ₀Used,hQ₁Used]
    exact ⟨List.mem_append_left _ h,List.mem_append_left _ (List.mem_append_left _ h)⟩
  have hTempFinal : Q₂.apply.temporary = ∅ := by
    change (Q₁.apply.temporary \ Q₂.restore) ∪ Q₂.newTemporary = _
    rw [hQ₁Temp,hQ₂R,hQ₂T,Finset.sdiff_self,Finset.union_empty]
  refine ⟨Q₂.apply,-x,hTempFinal,hB₂,?_,?_,?_,?_,rfl,?_⟩
  · intro v hv
    obtain ⟨h₀,h₁⟩ := hUsed v hv
    exact ⟨by rw [Q₂.used_append]; exact List.mem_append_left _ h₁,
      (Q₂.value_kept v h₁).trans ((Q₁.value_kept v h₀).trans (Q₀.value_kept v hv))⟩
  · rw [Q₂.value_kept spare hSpare₁,Q₁.value_kept spare hSpare₀,hSpare]
  · have hLeftLeast (a : ℤ) (ha : a ∈ Q₁.newRows.map Prod.snd) : -x < a :=
      by simpa only [hNegX] using (hSafe a (List.mem_append_left _ (hVals₁ ▸ ha))).2.1
    have hRightLeast (a : ℤ) (ha : a ∈ Q₂.newRows.map Prod.snd) : -x < a :=
      by simpa only [hNegX] using (hSafe a (List.mem_append_right _ (hVals₂ ▸ ha))).2.1
    exact Q₂.strict_minimum_kept (Q₁.strict_minimum_kept hLeast₀ hLeftLeast) hRightLeast

  · rw [Q₂.used_append,hQ₁Used,hKeys₂]
    simp only [List.append_assoc]
  · intro a ha
    change -x ≤ a ∧ a ≤ 3*M
    have hs (h : a ∈ ls ++ rs) : -x ≤ a ∧ a ≤ 3*M := by
      obtain ⟨_,hl,hr⟩ := hSafe a h
      change a ≤ 2*M+10*(N:ℤ)+6*K at hr
      dsimp only [x]
      omega
    rw [Q₂.values_append,hVals₂,Q₁.values_append,hVals₁,Q₀.values_append,hVals₀'] at ha
    rcases List.mem_append.mp ha with ha|ha
    · rcases List.mem_append.mp ha with ha|ha
      · rcases List.mem_append.mp ha with ha|ha
        · have := abs_le.mp (hK a ha)
          dsimp only [x] at *
          omega
        · simp only [List.mem_cons,List.not_mem_nil,or_false] at ha
          dsimp only [x] at *
          omega
      · exact hs (List.mem_append_left _ ha)
    · exact hs (List.mem_append_right _ ha)

theorem exists_saved_path_minimum (P : PartialRows parent root)
    {p q head spare : V} (left right : List V)
    (hKeys : ([head,spare] ++ left ++ right).Nodup)
    (hLeftLen : left.length = 10) (hRightLen : right.length = 10)
    (hNew : ∀ v ∈ [head,spare] ++ left ++ right, v ∉ P.used)
    (hp : p ∈ P.used) (hTemp : P.temporary = {q})
    (hp₀ : P.value p ≠ 0) (hq₀ : P.value q ≠ 0)
    (hEdge : parent spare = head)
    (hLeft : (p :: left ++ [head]).IsChain (fun a b => parent b = a))
    (hRight : (spare :: right ++ [q]).IsChain (fun a b => parent b = a))
    {K : ℤ} (hK : ∀ a ∈ P.rows.map Prod.snd, |a| ≤ K) (hP : P.Balanced 0) :
    ∃ R : PartialRows parent root, ∃ missing : ℤ, R.temporary = ∅ ∧ R.Balanced missing ∧
      (∀ v ∈ P.used, v ∈ R.used ∧ R.value v = P.value v) ∧ R.value spare = missing ∧
      ∀ v ∈ R.used, v ≠ spare → missing < R.value v := by
  obtain ⟨R,z,hT,hB,hU,hS,hMin,_⟩ := P.exists_saved_path_data left right hKeys hLeftLen hRightLen
    hNew hp hTemp hp₀ hq₀ hEdge hLeft hRight hK hP
  exact ⟨R,z,hT,hB,hU,hS,hMin⟩

end HarmoniousTrees.Compact.PartialRows
