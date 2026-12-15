module

public import HarmoniousTrees.Compact.ReservoirEndpointTable

@[expose] public section

/-! The auxiliary least label lies strictly below the core and every
new return site. -/

namespace HarmoniousTrees.Compact.ReservoirCoreSetup.RequestSeed

open GroupedRankPairs ProviderLayout

variable {V Leaf : Type*} [Fintype V] [DecidableEq V] {G : SimpleGraph V}
  [Fintype G.edgeSet] [DecidableRel G.Adj] {g : V}
variable {O : RootedOrientation G g} {hTree : G.IsTree}
variable {hubs candidates : Finset V} {hubLabel : V → ℤ} {Q I B : ℕ}
variable {rank : {v : V // v ∉ hubs} ≃ Rank I}
variable (core : ReservoirCoreSetup O hTree hubs candidates hubLabel (Q : ℤ) I B rank)
variable {available : V → Finset Leaf} (seed : core.RequestSeed available)

theorem preparedPath_interiors_bounded {M : ℕ} (layout : RequestLayout core seed M)
    (hg : g ∈ hubs) (hQ : 0 < Q) (hM : 0 < M) (hMQ : M ≤ Q) {guard : ℤ} (hGuard : 0 < guard)
    (hShifts : ∀ d ∈ unmatchedShifts core seed, AllowedShift guard d)
    (paths : PreparedPaths core seed layout guard (-50 * Q)) (values : Batch core layout → ℤ)
    (hValues : ∀ b, values b ∈ Set.Icc (8 * (Q : ℤ)) (9 * (Q : ℤ))) (a : PathIndex core seed) :
    let W := reservoirWalkLeast Q guard (unmatchedShifts core seed)
    let p := paths.path a.1 a.2
    p.start.eval values ∈ Set.Icc (W + 20 * Q) (27 * Q) ∧
    p.finish.eval values ∈ Set.Icc (W + 20 * Q) (27 * Q) ∧
      ∀ x ∈ (p.leafRoute values).interior, x ∈ Set.Icc (W + 2 * Q) (45 * Q) := by
  classical
  intro W p
  have hQi : 0 < (Q : ℤ) := by exact_mod_cast hQ
  have hLeast : W ≤ -70 * (Q : ℤ) := reservoirWalkLeast_le hGuard (unmatchedShifts core seed) hShifts
  have hShift (i : RequestIndex core seed) : core.actualRequestShifts (requests core seed) i ≤ 2 * Q :=
    actualRequestShift_le core seed hg hQ i
  have hDigit : -(4 * (Q : ℤ)) ≤ layout.allocation.batchDigit p.second ∧
      layout.allocation.batchDigit p.second ≤ -(3 * (Q : ℤ)) := by
    change -(4 * (Q : ℤ)) ≤ layout.allocation.batchDigit (paths.path a.1 a.2).second ∧ _
    rw [paths.secondBatch, layout.allocation.batchFor_eq_digit]
    have h := digit_bounds hM hMQ (hShift a.1)
    exact ⟨h.2.2.1, h.2.2.2.le⟩
  suffices he : p.start.eval values ∈ Set.Icc (W + 20 * Q) (27 * Q) ∧
      p.finish.eval values ∈ Set.Icc (W + 20 * Q) (27 * Q) by
    refine ⟨he.1, he.2, ?_⟩
    intro x hx
    exact p.interior_in_reservoir_interval values hQi hValues hDigit he.1 he.2 x (by simpa [TwoDigitPath.leafRoute] using hx)
  cases hOwn : pathOwner core seed a with
  | inl v =>
    have hP := (pathOwner_child core seed hg a v hOwn).2.1
    let x := integerLabel core layout values v.val
    let z := integerLabel core layout values (O.parent v)
    have hx := abs_le.mp (integerLabel_abs_le core layout values hM hMQ (fun i _ => hShift i) hValues v.val)
    change -(13 * (Q : ℤ)) ≤ x ∧ x ≤ 13 * Q at hx
    have hz : -(Q : ℤ) ≤ z ∧ z ≤ Q := by
      rw [show z = core.fixed.label (O.parent v) from by simp [z, integerLabel, hP]]
      exact abs_le.mp (fixedLabel_abs_le core _ hP)
    have h := preparedPath_coreEndpoints core seed layout paths a v hOwn values
    have h₁ : p.start.eval values = (if v.val ∈ core.providers then 2 * x else x - if v.val ∈ core.exceptionalVertices then Q else 0) :=
      by simpa [p, x] using h.1
    have h₂ : p.finish.eval values = (if v.val ∈ core.providers then x + z + x else x + z) := h.2
    rw [h₁, h₂]
    simp only [Set.mem_Icc]
    by_cases hv : v.val ∈ core.providers
    · simp only [hv, ite_true]
      omega
    · by_cases he : v.val ∈ core.exceptionalVertices <;> simp [hv, he] <;> omega
  | inr j =>
    have h := preparedPath_auxiliaryEndpoints core seed layout paths a j hOwn values
    have hStart := (auxiliaryEndpoint_inventory core seed hGuard hShifts false).2 j
    have hFinish := (auxiliaryEndpoint_inventory core seed hGuard hShifts true).2 j
    change p.start.eval values = auxEndpoint core seed guard j false ∧
      p.finish.eval values = auxEndpoint core seed guard j true at h
    rw [h.1, h.2]
    exact ⟨⟨hStart.2.1, by have hp := hStart.2.2; omega⟩, ⟨hFinish.2.1, by have hp := hFinish.2.2; omega⟩⟩

theorem actualEarlier_bounded {M : ℕ} (layout : RequestLayout core seed M) [Nonempty (Batch core layout)]
    (hg : g ∈ hubs) (hQ : 0 < Q) (hM : 0 < M) (hMQ : M ≤ Q) {guard : ℤ} (hGuard : 0 < guard)
    (hShifts : ∀ d ∈ unmatchedShifts core seed, AllowedShift guard d)
    (values : Batch core layout → ℤ) (hValues : ∀ b, values b ∈ Set.Icc (8 * (Q : ℤ)) (9 * (Q : ℤ)))
    (k : ActualOldKey core seed guard) :
    ((actualEarlier core seed layout guard k).form layout.allocation.batchDigit).eval values ∈
      Set.Icc (reservoirWalkLeast Q guard (unmatchedShifts core seed)) (45 * (Q : ℤ)) := by
  classical
  let W := reservoirWalkLeast Q guard (unmatchedShifts core seed)
  let label := integerLabel core layout values
  let digit := layout.allocation.batchDigit (m := 12 * (I / B))
  have hQi : 0 < (Q : ℤ) := by exact_mod_cast hQ
  have hW : W ≤ -70 * (Q : ℤ) := reservoirWalkLeast_le hGuard (unmatchedShifts core seed) hShifts
  have hShift (i) (_ : i ∈ (Finset.univ : Finset (RequestIndex core seed))) := actualRequestShift_le core seed hg hQ i
  have hAbs (v : V) : -(13 * (Q : ℤ)) ≤ label v ∧ label v ≤ 13 * Q :=
    abs_le.mp (integerLabel_abs_le core layout values hM hMQ hShift hValues v)
  cases k with
  | inl k =>
    rw [actualEarlier, graphEarlier_core_eval core hg, ← integerLabel_eq_coreLabel core layout values]
    rcases k with ⟨(v | e), hk⟩
    · change label v ∈ Set.Icc W (45 * (Q : ℤ))
      exact ⟨by have h := (hAbs v).1; omega, by have h := (hAbs v).2; omega⟩
    · change edgeSum label e.val ∈ Set.Icc W (45 * (Q : ℤ))
      have hL := hAbs e.val.out.1
      have hR := hAbs e.val.out.2
      rw [← RankedAffine.pair_eq_out e, edgeSum_mk]
      simp only [Set.mem_Icc]
      omega
  | inr k =>
    cases k with
    | exception v =>
      rw [actualEarlier, earlier_exceptional_value]
      have he := (Finset.mem_filter.mp v.property).2
      have hp : v.val.val ∉ core.providers := fun hp => Finset.disjoint_left.mp (core.exceptional_not_marked hg)
        he (Finset.mem_insert_of_mem hp)
      have h := abs_le.mp (fixedLabel_abs_le core v.val.val hp)
      simp only [EarlierSite.form, AffineForm.eval, Pi.zero_apply, zero_mul, Finset.sum_const_zero, add_zero, zero_add, Set.mem_Icc]
      omega
    | provider v finish =>
      let x := v.val.val
      have hx : x ∈ core.providers := (Finset.mem_filter.mp v.property).2
      have hP := (parent_fixed core seed hg (List.mem_toFinset.mp (Finset.mem_filter.mp v.property).1)).1
      have hParent := abs_le.mp (fixedLabel_abs_le core (O.parent v.val) hP)
      have hLabel := hAbs x
      rw [actualEarlier, earlier_doubled_value]
      have hx' : v.val.val ∈ core.providers := hx
      simp only [placement, ProviderTags.fromSlots, dite_eq_left hx']
      let pos := vertexSlots core layout ⟨x, hx⟩
      let sign : ℤ := if pos.2 then -1 else 1
      let mag := values pos.1.1 - if pos.1.2 then digit pos.1.1 else 0
      have hX : label x = sign * mag := by simp only [label, integerLabel, dite_eq_left hx]; rfl
      change (providerForm digit pos.1.1 (2 * sign) pos.1.2
        (if finish then core.fixed.label (O.parent v.val) else 0)).eval values ∈ Set.Icc W (45 * (Q : ℤ))
      rw [providerForm_eval, mul_assoc, show sign * (values pos.1.1 - if pos.1.2 then digit pos.1.1 else 0) = label x from hX.symm]
      cases finish <;> simp only [Bool.false_eq_true, ite_false, ite_true, Set.mem_Icc] <;> omega
    | walk i =>
      let walk := earlierWalk core seed guard
      change ((EarlierSite.constant walk[i.val]).form digit).eval values ∈ Set.Icc W (45 * (Q : ℤ))
      simp only [EarlierSite.form, AffineForm.eval, Pi.zero_apply, zero_mul, Finset.sum_const_zero, add_zero, zero_add]
      rcases List.mem_cons.mp (List.getElem_mem (l := walk) i.isLt) with h | h
      · rw [h]
        exact ⟨le_rfl, by omega⟩
      · obtain ⟨hLow, hHigh⟩ := (reservoirWalkSites_distinct hQi hGuard (unmatchedShifts core seed) hShifts).2 _ h
        refine ⟨hLow.le, ?_⟩
        rcases hHigh with hNeg | ⟨j, _, _, hNeg⟩
        · exact hNeg.trans (by omega)
        · rw [hNeg]
          exact (mul_nonpos_of_nonpos_of_nonneg (neg_nonpos.mpr (Int.natCast_nonneg j)) hQi.le).trans (by omega)

end HarmoniousTrees.Compact.ReservoirCoreSetup.RequestSeed
