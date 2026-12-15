module

public import HarmoniousTrees.Compact.NeutralBridge

@[expose] public section

/-! Filling consecutive eleven-edge gaps while protecting every old site. -/

namespace HarmoniousTrees.Compact

theorem bridge_internal_length (p q w : ℤ) : (bridgeInternal p q w).length = 10 := rfl

theorem bridge_internal_abs_le {p q w Q W v : ℤ}
    (hp : |p| ≤ Q) (hq : |q| ≤ Q) (hw : |w| ≤ W)
    (hv : v ∈ bridgeInternal p q w) : |v| ≤ 5 * W + 6 * Q := by
  have hp' := abs_le.mp hp
  have hq' := abs_le.mp hq
  have hw' := abs_le.mp hw
  have hQ : 0 ≤ Q := (abs_nonneg p).trans hp
  have hW : 0 ≤ W := (abs_nonneg w).trans hw
  let t := 2 * w + p - q
  have ht : -(2 * W + 2 * Q) ≤ t ∧ t ≤ 2 * W + 2 * Q := by
    dsimp [t]
    constructor <;> linarith only [hp'.1, hp'.2, hq'.1, hq'.2, hw'.1, hw'.2]
  change v ∈ [2*t-p,-t,2*t,-w-2*t,w,q-w,t-p,t,-2*t,-w] at hv
  simp only [List.mem_cons, List.not_mem_nil, or_false] at hv
  rcases hv with rfl|rfl|rfl|rfl|rfl|rfl|rfl|rfl|rfl|rfl <;>
    apply abs_le.mpr <;> constructor <;>
    linarith only [hp'.1, hp'.2, hq'.1, hq'.2, hw'.1, hw'.2, ht.1, ht.2, hQ, hW]

theorem positive_interval_card (N : ℕ) : (Finset.Icc 1 (N : ℤ)).card = N := by
  rw [Int.card_Icc, add_sub_cancel_right, Int.toNat_natCast]

theorem exists_fresh_positive (S : Finset ℤ) {N : ℕ} (hSize : S.card < N) :
    ∃ w : ℤ, 0 < w ∧ w ≤ (N : ℤ) ∧ w ∉ S := by
  have hMissing : ∃ w ∈ Finset.Icc 1 (N : ℤ), w ∉ S := by
    by_contra! h
    apply (Nat.not_le_of_lt hSize)
    simpa only [positive_interval_card] using Finset.card_le_card h
  obtain ⟨w,hw, hNew⟩ := hMissing
  exact ⟨w, by have := (Finset.mem_Icc.mp hw).1; omega, (Finset.mem_Icc.mp hw).2, hNew⟩

private theorem exists_bounded_single_bridge (p q : ℤ) (S : Finset ℤ) {cap : ℕ} {Q : ℤ}
    (hCap : S.card ≤ cap) (hp : p ≠ 0) (hq : q ≠ 0) (hpQ : |p| ≤ Q) (hqQ : |q| ≤ Q) :
    ∃ inside : List ℤ, inside.length = 10 ∧ inside.Nodup ∧
      (∀ x ∈ inside, x ∉ S ∧ |x| ≤ 5 * ((20*(10+cap)+1 : ℕ) : ℤ) + 6*Q) ∧
      NeutralGap p q inside := by
  let N := 20*(10+cap)+1
  have hChoices : 20 * (10+S.card) < (Finset.Icc (1 : ℤ) (N : ℤ)).card := by
    rw [positive_interval_card]
    dsimp [N]
    omega
  obtain ⟨w, hw, hN, hFresh, hNeutral⟩ := exists_neutral_bridge p q hp hq _ _ hChoices
  have hw' := Finset.mem_Icc.mp hw
  have hAbs : |w| ≤ (N : ℤ) := by
    rw [abs_of_nonneg (by omega : 0 ≤ w)]
    exact hw'.2
  exact ⟨bridgeInternal p q w, bridge_internal_length _ _ _, hN,
    fun x hx => ⟨hFresh x hx, bridge_internal_abs_le hpQ hqQ hAbs hx⟩, hNeutral⟩

/-- A gap of `11*m` edges, with fresh nonzero positions and a magnitude bound
uniform in `m`. The protected set includes zero and both endpoints. -/
theorem exists_neutral_bridge_chain {m cap : ℕ} {p q Q : ℤ} (S : Finset ℤ)
    (hm : 0 < m) (hSize : S.card + 11*m ≤ cap)
    (hZero : 0 ∈ S) (hpS : p ∈ S) (hqS : q ∈ S)
    (hp : p ≠ 0) (hq : q ≠ 0) (hpQ : |p| ≤ Q) (hqQ : |q| ≤ Q)
    (hQ : ((cap+1 : ℕ) : ℤ) ≤ Q) :
    ∃ inside : List ℤ, inside.length + 1 = 11*m ∧ inside.Nodup ∧
      (∀ x ∈ inside, x ∉ S ∧ |x| ≤ 5 * ((20*(10+cap)+1 : ℕ) : ℤ) + 6*Q) ∧
      NeutralGap p q inside := by
  induction m generalizing p S with
  | zero => omega
  | succ m ih =>
    by_cases hm' : m = 0
    · subst m
      obtain ⟨inside, hi, hn, hf, hg⟩ := exists_bounded_single_bridge p q S
        (by omega : S.card ≤ cap) hp hq hpQ hqQ
      exact ⟨inside, by omega, hn, hf, hg⟩
    · obtain ⟨u, hu, huCap, huFresh⟩ := exists_fresh_positive S (by omega : S.card < cap+1)
      let S' := insert u S
      have hCard : S'.card = S.card+1 := Finset.card_insert_of_notMem huFresh
      have huQ : |u| ≤ Q := by rw [abs_of_pos hu]; exact huCap.trans hQ
      obtain ⟨left, hl, hlN, hlFresh, hlGap⟩ := exists_bounded_single_bridge p u S'
        (by omega : S'.card ≤ cap) hp hu.ne' hpQ huQ
      let S'' := S' ∪ left.toFinset
      have hSub : S' ⊆ S'' := Finset.subset_union_left
      have hOld : S ⊆ S' := fun x hx => Finset.mem_insert_of_mem hx
      have hLeft : left.toFinset ⊆ S'' := Finset.subset_union_right
      have hCard' : S''.card ≤ S.card+11 := by
        have h : S''.card ≤ S'.card + left.toFinset.card := Finset.card_union_le _ _
        have hh := List.toFinset_card_le left
        omega
      obtain ⟨right, hr, hrN, hrFresh, hrGap⟩ := ih S'' (by omega) (by omega)
        (hSub (hOld hZero)) (hSub (Finset.mem_insert_self u S)) (hSub (hOld hqS)) hu.ne' huQ
      have huBound : |u| ≤ 5 * ((20*(10+cap)+1 : ℕ) : ℤ) + 6*Q := by
        have hQ' : 0 ≤ Q := (abs_nonneg u).trans huQ
        have hPos : 0 ≤ ((20*(10+cap)+1 : ℕ) : ℤ) := by positivity
        linarith
      refine ⟨left ++ u :: right, by simp [hl]; omega, ?_, ?_, hlGap.append hrGap⟩
      · refine List.nodup_append.mpr ⟨hlN, List.nodup_cons.mpr ⟨?_,hrN⟩,?_⟩
        · intro h
          exact (hrFresh u h).1 (hSub (Finset.mem_insert_self u S))
        · intro x hx y hy hxy
          subst y
          rcases List.mem_cons.mp hy with huEq | hy'
          · subst x
            exact (hlFresh u hx).1 (Finset.mem_insert_self u S)
          · exact (hrFresh x hy').1 (hLeft (List.mem_toFinset.mpr hx))
      · intro x hx
        rcases List.mem_append.mp hx with hL | hR
        · exact ⟨fun h => (hlFresh x hL).1 (hOld h), (hlFresh x hL).2⟩
        · rcases List.mem_cons.mp hR with hU | hNext
          · subst x
            exact ⟨huFresh, huBound⟩
          · exact ⟨fun h => (hrFresh x hNext).1 (hSub (hOld h)), (hrFresh x hNext).2⟩

end HarmoniousTrees.Compact
