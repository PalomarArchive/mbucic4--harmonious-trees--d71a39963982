module

public import HarmoniousTrees.Compact.FreePacket

@[expose] public section

/-! Install the eleven fixed labels of a simulated packet and keep its
three affine positions free for a later repair or closing forest. -/

namespace HarmoniousTrees.Compact

variable {V : Type*} [DecidableEq V] {parent : V → V} {root : V}

theorem exists_simulated_packet_setup_transfer (P : PartialRows parent root) {v : V}
    (place : SimulatedPlace parent v) (protect : Finset ℤ) (hv : v ∈ P.used)
    (hPre : ∀ i, place.preliminary i ∉ P.used) (hFree : ∀ i, place.free i ∉ P.used)
    (hp : P.value v ≠ 0) :
    ∃ (Q : P.Patch) (F : FreePacket Q.apply),
      Q.restore = ∅ ∧ Q.newTemporary = ∅ ∧ Q.Transfer [] [] ∧
      (∀ a ∈ Q.newRows.map Prod.snd, a ∉ protect) ∧
      (∀ a ∈ F.rows.map Prod.snd, a = 0 ∨ a = P.value v ∨ a ∉ protect) ∧
      F.head = place.children 7 ∧ F.spare = place.below 7 ∧
      F.temporary = ∅ ∧ F.rows.map Prod.fst = List.ofFn place.free ∧
      Q.newRows.map Prod.fst = List.ofFn place.preliminary ∧
      ∃ X : ℤ, 0 < X ∧ X ≤ ((22*(11+((P.rows.map Prod.snd).toFinset ∪ protect).card)+1 : ℕ):ℤ) ∧
        (∀ i, Q.apply.value (place.preliminary i) = simulatedPrelim (P.value v) X i) ∧
        Q.newRows.map Prod.snd = List.ofFn (simulatedPrelim (P.value v) X) ∧
        (∀ a ∈ Q.newRows.map Prod.snd, |a| ≤ 2*X+5*|P.value v|) ∧
        F.rows.map Prod.snd = [0,P.value v,X+2*P.value v] := by
  let S := (P.rows.map Prod.snd).toFinset ∪ protect
  obtain ⟨X,hX,hXBound,hInj,hFresh,hMagnitude⟩ := exists_simulated_prelim S hp
  let labels := simulatedPrelim (P.value v) X
  let L := List.ofFn (fun i => (place.preliminary i,labels i))
  have hKeys : L.map Prod.fst = List.ofFn place.preliminary := by simp [L]
  have hLabels : L.map Prod.snd = List.ofFn labels := by simp [L]
  have hKeyN : (L.map Prod.fst).Nodup :=
    hKeys.symm ▸ List.nodup_ofFn_ofInjective place.preliminary_injective
  have hValN : (L.map Prod.snd).Nodup :=
    hLabels.symm ▸ List.nodup_ofFn_ofInjective hInj
  have hLFresh : ∀ a ∈ L.map Prod.snd, a ∉ S := by
    rw [hLabels]
    intro a ha
    obtain ⟨i,rfl⟩ := List.mem_ofFn.mp ha
    exact hFresh i
  have hChild (i : Fin 7) : place.children (i.castSucc) ∈ L.map Prod.fst := by
    rw [hKeys]
    exact List.mem_ofFn.mpr ⟨⟨i.val,i.isLt.trans (by decide)⟩,by fin_cases i <;> rfl⟩
  have hpReady (i : Fin 11) : parent (place.preliminary i) ∈ P.used ++ L.map Prod.fst := by
    fin_cases i
    all_goals try solve | simpa [SimulatedPlace.preliminary,place.child_parent] using
      (List.mem_append_left (L.map Prod.fst) hv)
    · simpa [SimulatedPlace.preliminary,place.below_parent] using
        (List.mem_append_right P.used (hChild 2))
    · simpa [SimulatedPlace.preliminary,place.below_parent] using
        (List.mem_append_right P.used (hChild 3))
    · simpa [SimulatedPlace.preliminary,place.below_parent] using
        (List.mem_append_right P.used (hChild 4))
    · simpa [SimulatedPlace.preliminary,place.below_parent] using
        (List.mem_append_right P.used (hChild 0))
  let Q : P.Patch :=
    ⟨L,∅,∅,hKeyN,hValN,fun w hw => by
        rw [hKeys] at hw
        obtain ⟨i,rfl⟩ := List.mem_ofFn.mp hw
        exact hPre i,
      fun a ha hUsed => hLFresh a ha (Finset.mem_union_left _ (List.mem_toFinset.mpr hUsed)),
      Finset.empty_subset _,
      fun v hv => (Finset.notMem_empty v hv).elim,
      fun v hv => (Finset.notMem_empty v hv).elim,
      fun w hw _ => by
        rw [hKeys] at hw
        obtain ⟨i,rfl⟩ := List.mem_ofFn.mp hw
        exact hpReady i⟩
  have hUse (i : Fin 11) : place.preliminary i ∈ Q.apply.used := by
    change place.preliminary i ∈ (P.rows ++ L).map Prod.fst
    rw [List.map_append,hKeys]
    exact List.mem_append_right _ (List.mem_ofFn.mpr ⟨i,rfl⟩)
  have hvKeep : Q.apply.value v = P.value v := Q.value_kept v hv
  have hAssign (i : Fin 11) : Q.apply.value (place.preliminary i) = labels i :=
    Q.value_added _ _ (List.mem_ofFn.mpr ⟨i,rfl⟩)
  have hFreeFresh (i : Fin 3) : place.free i ∉ Q.apply.used := by
    intro h
    change place.free i ∈ (P.rows ++ L).map Prod.fst at h
    rw [List.map_append,hKeys] at h
    rcases List.mem_append.mp h with ho|hn
    · exact hFree i ho
    · obtain ⟨j,he⟩ := List.mem_ofFn.mp hn
      exact place.free_ne_preliminary i j he.symm
  have hpColour (i : Fin 11) : Q.apply.value (parent (place.preliminary i)) =
      simulatedPrelimParent (P.value v) X i := by
    have h₂ := hAssign (2 : Fin 11)
    have h₃ := hAssign (3 : Fin 11)
    have h₄ := hAssign (4 : Fin 11)
    have h₀ := hAssign (0 : Fin 11)
    fin_cases i <;>
      simp [labels,SimulatedPlace.preliminary,place.child_parent,place.below_parent,
        simulatedPrelimParent,simulatedPrelim,hvKeep] at h₂ h₃ h₄ h₀ ⊢ <;> assumption
  have hIncoming (i : Fin 11) : Q.apply.colour (place.preliminary i) =
      simulatedPrelimParent (P.value v) X i+labels i := by
    have hKey : place.preliminary i ∈ Q.newRows.map Prod.fst := by
      change place.preliminary i ∈ L.map Prod.fst
      rw [hKeys]
      exact List.mem_ofFn.mpr ⟨i,rfl⟩
    rw [Q.new_actual_colour hKey (by simp [Q]),hAssign,hpColour,add_comm]
  have hB : Q.Transfer [] [] := by
    have hRestore : Q.restoredChildren = [] := by simp [PartialRows.Patch.restoredChildren,Q]
    have hIn : (List.ofFn place.preliminary).map Q.apply.colour =
        List.ofFn (fun i => simulatedPrelimParent (P.value v) X i+labels i) := by
      rw [List.map_ofFn]
      exact congrArg List.ofFn (funext hIncoming)
    change ([] ++ (Q.restoredChildren ++ L.map Prod.fst).map Q.apply.colour).Perm
      (Q.restoredChildren.map P.colour ++ L.map Prod.snd ++ [])
    rw [hRestore,hKeys,hLabels]
    simpa only [List.nil_append,List.map_nil,List.append_nil,hIn,labels] using
      simulatedPrelim_neutral (P.value v) X
  have hZero : 0 ∈ S := Finset.mem_union_left _ (List.mem_toFinset.mpr (by
    simpa only [P.root_value] using P.value_mem_rows P.root_used))
  have hOne : X+P.value v ≠ 0 := by
    intro h
    apply hFresh 1
    change X+P.value v ∈ S
    rwa [h]
  have hTwo : X+2*P.value v ≠ 0 := by
    intro h
    apply hFresh 2
    change X+2*P.value v ∈ S
    rwa [h]
  have hV : v ∈ Q.apply.used := List.mem_map.mpr (by
    obtain ⟨r, hr, he⟩ := List.mem_map.mp hv
    exact ⟨r,List.mem_append_left L hr,he⟩)
  let F := FreePacket.simulated Q.apply place X hV hUse
    (by simpa only [hvKeep,labels] using hAssign) hFreeFresh
    (hvKeep.symm ▸ hp) (hvKeep.symm ▸ hOne) (hvKeep.symm ▸ hTwo)
  refine ⟨Q,F,rfl,rfl,hB,?_,?_,rfl,rfl,rfl,?_,hKeys,⟨X,hX,hXBound,hAssign,hLabels,?_,?_⟩⟩
  · intro a ha h
    exact hLFresh a ha (Finset.mem_union_right _ h)
  · intro a ha
    change a ∈ [0,Q.apply.value v,X+2*Q.apply.value v] at ha
    rw [hvKeep] at ha
    simp only [List.mem_cons,List.not_mem_nil,or_false] at ha
    rcases ha with rfl|rfl|rfl
    · exact Or.inl rfl
    · exact Or.inr (Or.inl rfl)
    · exact Or.inr (Or.inr (fun h => hFresh 2 (Finset.mem_union_right _ h)))
  · simp [F,FreePacket.simulated,SimulatedPlace.free,List.ofFn_succ]
  · intro a ha
    change a ∈ L.map Prod.snd at ha
    rw [hLabels] at ha
    obtain ⟨i,rfl⟩ := List.mem_ofFn.mp ha
    exact hMagnitude i
  · change [0,Q.apply.value v,X+2*Q.apply.value v] = _
    rw [hvKeep]

theorem exists_simulated_packet_setup (P : PartialRows parent root) {v : V}
    (place : SimulatedPlace parent v) (protect : Finset ℤ) (hv : v ∈ P.used)
    (hPre : ∀ i, place.preliminary i ∉ P.used) (hFree : ∀ i, place.free i ∉ P.used)
    (hp : P.value v ≠ 0) {missing : ℤ} (hP : P.Balanced missing) :
    ∃ (Q : P.Patch) (F : FreePacket Q.apply),
      Q.restore = ∅ ∧ Q.newTemporary = ∅ ∧ Q.apply.Balanced missing ∧
      (∀ a ∈ Q.newRows.map Prod.snd, a ∉ protect) ∧
      (∀ a ∈ F.rows.map Prod.snd, a = 0 ∨ a = P.value v ∨ a ∉ protect) ∧
      F.head = place.children 7 ∧ F.spare = place.below 7 ∧
      F.temporary = ∅ ∧ F.rows.map Prod.fst = List.ofFn place.free ∧
      Q.newRows.map Prod.fst = List.ofFn place.preliminary ∧
      ∃ X : ℤ, 0 < X ∧ X ≤ ((22*(11+((P.rows.map Prod.snd).toFinset ∪ protect).card)+1 : ℕ):ℤ) ∧
        (∀ i, Q.apply.value (place.preliminary i) = simulatedPrelim (P.value v) X i) ∧
        Q.newRows.map Prod.snd = List.ofFn (simulatedPrelim (P.value v) X) ∧
        (∀ a ∈ Q.newRows.map Prod.snd, |a| ≤ 2*X+5*|P.value v|) ∧
        F.rows.map Prod.snd = [0,P.value v,X+2*P.value v] := by
  obtain ⟨Q,F,hR,hT,hTransfer,hRest⟩ := exists_simulated_packet_setup_transfer P place protect hv hPre hFree hp
  exact ⟨Q,F,hR,hT,hTransfer.balance hP (by rfl),hRest⟩

end HarmoniousTrees.Compact
