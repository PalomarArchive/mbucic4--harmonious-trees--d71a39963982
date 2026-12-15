module

public import HarmoniousTrees.Compact.HubSupply

@[expose] public section

/-! Add one remaining descendant of the saved place, keeping a least
missing label and drawing only the necessary hub leaves. -/

namespace HarmoniousTrees.Compact.PartialRows

variable {V : Type*} [DecidableEq V] {parent : V → V} {root : V}

theorem install_saved_descendant (P : PartialRows parent root) {v : V}
    (hv : v ∉ P.used) (hParent : parent v ∈ P.used)
    (positives negatives : List V) (hKeys : (v :: (positives ++ negatives)).Nodup)
    (hFresh : ∀ u ∈ positives ++ negatives, u ∉ P.used)
    (hParents : ∀ u ∈ positives ++ negatives, parent u ∈ P.used)
    {A B z upper : ℤ} (hAB : 0 ≤ A*B) (hDistinct : B ≠ -A)
    (hPath : ∀ r d : ℤ, 0 ≤ d → Nonempty (IntervalPath A B r d))
    (hPos : ∀ u ∈ positives, P.value (parent u) = B)
    (hNeg : ∀ u ∈ negatives, P.value (parent u) = -A)
    (hPosSize : (|P.value (parent v)|+A*B).toNat ≤ positives.length)
    (hNegSize : A = 0 ∨ (|P.value (parent v)|+A*B).toNat ≤ negatives.length)
    (hSpan : z ≤ upper) (hP : P.Balanced z)
    (hBounds : ∀ a ∈ P.rows.map Prod.snd, z ≤ a ∧ a ≤ upper) :
    ∃ (leaves : List V) (Q : P.Patch) (least : ℤ),
      leaves.length ≤ (|P.value (parent v)|+A*B).toNat ∧
      (∀ u ∈ leaves, u ∈ positives ++ negatives) ∧
      (Q.newRows.map Prod.fst).Perm (v :: leaves) ∧
      Q.restore = ∅ ∧ Q.newTemporary = ∅ ∧ Q.apply.Balanced least ∧
      z-|P.value (parent v)| ≤ least ∧ least ≤ z ∧
      ∀ a ∈ Q.apply.rows.map Prod.snd, least ≤ a ∧ a ≤ upper+|P.value (parent v)|+A*B+1 := by
  let p := P.value (parent v)
  obtain ⟨L⟩ := exists_least_extension (p := p) hSpan hAB hPath
  let wanted := L.arrows.map (fun e => e.2-e.1)
  have hLen : wanted.length ≤ (|p|+A*B).toNat := by
    have hNonneg : 0 ≤ |p|+A*B := add_nonneg (abs_nonneg _) hAB
    have he : ((|p|+A*B).toNat:ℤ) = |p|+A*B := Int.toNat_of_nonneg hNonneg
    have h := L.uses
    rw [← he] at h
    simpa only [wanted,List.length_map,Int.ofNat_le] using h
  have hWanted (s : ℤ) (hs : s ∈ wanted) : s = B ∨ s = -A := by
    obtain ⟨e,he,rfl⟩ := List.mem_map.mp hs
    rcases L.moves e he with h|h
    · exact Or.inl (by omega)
    · exact Or.inr (by omega)
  have hNegDemand : (wanted.filter (fun s => s == -A)).length ≤ negatives.length := by
    rcases hNegSize with rfl|hneg
    · have he : wanted.filter (fun s => s == -0) = [] := by
        apply List.eq_nil_iff_forall_not_mem.mpr
        intro s hs
        obtain ⟨hs',hVal⟩ := List.mem_filter.mp hs
        obtain ⟨e,he,rfl⟩ := List.mem_map.mp hs'
        exact L.moves_nonzero _ he (by simpa using beq_iff_eq.mp hVal)
      rw [he]
      exact Nat.zero_le _
    · exact List.filter_sublist.length_le.trans (hLen.trans hneg)
  obtain ⟨leaves,hLeafN,hBelongs,hExact⟩ := exists_keys_for_two_shifts (P.value ∘ parent)
    positives negatives (List.nodup_cons.mp hKeys).2 wanted hDistinct hPos hNeg hWanted
    (List.filter_sublist.length_le.trans (hLen.trans hPosSize))
    hNegDemand
  have hIn (u : V) (hu : u ∈ leaves) : u ∈ positives ++ negatives := List.mem_append.mpr (hBelongs u hu)
  have hK : (v :: leaves).Nodup :=
    List.nodup_cons.mpr ⟨fun h => (List.nodup_cons.mp hKeys).1 (hIn v h),hLeafN⟩
  have hN : ∀ u ∈ v :: leaves, u ∉ P.used := by
    intro u hu
    rcases List.mem_cons.mp hu with rfl|hu
    · exact hv
    · exact hFresh u (hIn u hu)
  have hParents' : ∀ u ∈ v :: leaves, parent u ∈ P.used := by
    intro u hu
    rcases List.mem_cons.mp hu with rfl|hu
    · exact hParent
    · exact hParents u (hIn u hu)
  obtain ⟨Q,hKy,hRestore,hTemp,hBal,hRange⟩ :=
    P.install_least_extension L (v :: leaves) hK hN hParents' (hExact.cons p) hP hBounds
  have hLeafLen : leaves.length = wanted.length := by
    simpa only [List.length_map] using hExact.length_eq
  exact ⟨leaves,Q,L.least,hLeafLen ▸ hLen,hIn,hKy,hRestore,hTemp,hBal,L.lower,L.old_lower,hRange⟩

end HarmoniousTrees.Compact.PartialRows
