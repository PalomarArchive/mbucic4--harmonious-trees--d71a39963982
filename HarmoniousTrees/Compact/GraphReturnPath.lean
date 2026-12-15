module

public import HarmoniousTrees.Compact.ReservoirProviders
public import HarmoniousTrees.Compact.AllocatedPaths
public import HarmoniousTrees.Compact.AdjustedShifts
public import HarmoniousTrees.Compact.EarlierLayout

@[expose] public section

/-! Give each core arrow its actual four-step path, with its graph labels as
endpoints and with the exceptional or provider correction where required. -/

namespace HarmoniousTrees.Compact.ReservoirCoreSetup

open GroupedRankPairs

variable {V R : Type*} [Fintype V] [DecidableEq V] [DecidableEq R]
variable {G : SimpleGraph V} [Fintype G.edgeSet] [DecidableRel G.Adj] {g : V}
variable {O : RootedOrientation G g} {hTree : G.IsTree}
variable {hubs candidates : Finset V} {hubLabel : V → ℤ} {Q I B : ℕ}
variable {rank : {v : V // v ∉ hubs} ≃ Rank I}
variable (core : ReservoirCoreSetup O hTree hubs candidates hubLabel (Q : ℤ) I B rank)

namespace ProviderLayout

variable {requests : Finset R} {shift : R → ℕ} {M : ℕ} {starts : R → Finset V}
variable (layout : core.ProviderLayout requests shift M starts)

abbrev Batch := layout.allocation.Batch (12 * (I / B))

theorem batch_nonempty (hMass : 0 < I / B) : Nonempty (Batch core layout) := by
  have hProviders : core.providers.Nonempty := Finset.card_pos.mp (by rw [core.providerCount]; omega)
  obtain ⟨v, hv⟩ := hProviders
  exact ⟨(vertexSlots core layout ⟨v, hv⟩).1.1⟩

noncomputable def integerLabel (values : Batch core layout → ℤ) (v : V) : ℤ :=
  if hv : v ∈ core.providers then
    let pos := vertexSlots core layout ⟨v, hv⟩
    (if pos.2 then -1 else 1) * (values pos.1.1 - if pos.1.2 then layout.allocation.batchDigit pos.1.1 else 0)
  else core.fixed.label v

theorem integerLabel_eq_coreLabel [Nonempty (Batch core layout)] (values : Batch core layout → ℤ) :
    integerLabel core layout values = coreLabel core.providers (ProviderTags.fromSlots (vertexSlots core layout))
      core.fixed.label layout.allocation.batchDigit values := by
  funext v
  by_cases hv : v ∈ core.providers
  · rw [ProviderTags.fromSlots_label_of_mem _ hv, integerLabel, dite_eq_left hv]
  · simp [integerLabel, coreLabel, hv]

theorem fixedLabel_abs_le (v : V) (hv : v ∉ core.providers) : |core.fixed.label v| ≤ (Q : ℤ) := by
  by_cases h : v = core.high
  · rw [h, core.highValue, abs_of_nonneg (Int.natCast_nonneg _)]
  · have hB := abs_le.mp (core.fixedSmall v hv h)
    exact abs_le.mpr ⟨by omega, by omega⟩

theorem integerLabel_abs_le (values : Batch core layout → ℤ) (hM : 0 < M) (hMQ : M ≤ Q)
    (hShift : ∀ r ∈ requests, shift r ≤ 2 * Q)
    (hValues : ∀ b, values b ∈ Set.Icc (8 * (Q : ℤ)) (9 * (Q : ℤ))) (v : V) :
    |integerLabel core layout values v| ≤ 13 * (Q : ℤ) := by
  by_cases hv : v ∈ core.providers
  · let pos := vertexSlots core layout ⟨v, hv⟩
    let b := pos.1.1
    have hBound := provider_magnitude_range (show (0 : ℤ) < Q by omega)
      (layout.allocation.batchDigit_interval hM hMQ hShift b) (hValues b) pos.1.2
    have hNonneg : 0 ≤ values b - if pos.1.2 then layout.allocation.batchDigit b else 0 := by
      have h := hBound.1
      omega
    rw [integerLabel, dite_eq_left hv, abs_mul, abs_of_nonneg hNonneg]
    change |(if pos.2 then (-1 : ℤ) else 1)| * (values b - if pos.1.2 then layout.allocation.batchDigit b else 0) ≤ _
    have hSign : |(if pos.2 then (-1 : ℤ) else 1)| = 1 := by cases pos.2 <;> norm_num
    rw [hSign, one_mul]
    exact hBound.2
  · rw [integerLabel, dite_eq_right hv]
    exact (fixedLabel_abs_le core v hv).trans (by omega)

noncomputable def childDisplacement (v : {w : V // w ≠ g}) (exceptional : Bool) : ℤ :=
  adjustedShift (Q : ℤ) (core.fixed.label (O.parent v), exceptional)

theorem fixed_parent_displacement (hg : g ∈ hubs) (hQ : 0 < Q)
    (v : {w : V // w ≠ g}) (hParent : O.parent v ∉ core.providers) (hAway : O.parent v ≠ g)
    (exceptional : Bool) :
    childDisplacement core v exceptional ≠ 0 ∧ (childDisplacement core v exceptional).natAbs ≤ 2 * Q ∧
      (exceptional = true → 0 < childDisplacement core v exceptional) := by
  have hRoot : g ∉ core.providers := fun h => Finset.disjoint_left.mp core.hubsDisjoint hg h
  have hV : O.parent v ∈ (Finset.univ : Finset V) \ core.providers :=
    Finset.mem_sdiff.mpr ⟨Finset.mem_univ _, hParent⟩
  have hgV : g ∈ (Finset.univ : Finset V) \ core.providers := Finset.mem_sdiff.mpr ⟨Finset.mem_univ _, hRoot⟩
  have hNonzero : core.fixed.label (O.parent v) ≠ 0 := by
    intro he
    exact hAway (Sum.inl.inj (core.fixed.distinct (RankedAffine.mem_key_left.mpr hV) (RankedAffine.mem_key_left.mpr hgV)
      (he.trans core.fixed.zero.symm)))
  have hStrict : -(Q : ℤ) < core.fixed.label (O.parent v) := by
    by_cases he : O.parent v = core.high
    · rw [he, core.highValue]; omega
    · have h := (abs_le.mp (core.fixedSmall _ hParent he)).1
      omega
  have hBound := abs_le.mp (fixedLabel_abs_le core (O.parent v) hParent)
  cases exceptional
  · simp only [childDisplacement, adjustedShift, Bool.false_eq_true, ite_false, add_zero]
    exact ⟨hNonzero, by omega, by simp⟩
  · simp only [childDisplacement, adjustedShift, ite_true]
    exact ⟨by omega, by omega, fun _ => by omega⟩

theorem exists_core_child_return (r : requests) (v : {w : V // w ≠ g}) (exceptional : Bool)
    (hException : exceptional = true → v.val ∉ core.providers)
    (hStarts : exceptional = false → v.val ∈ starts r.val)
    (hParent : O.parent v ∉ core.providers) (hNonzero : childDisplacement core v exceptional ≠ 0)
    (hM : 0 < M) (hMQ : M ≤ Q) (hBound : shift r.val ≤ 2 * Q)
    (hMagnitude : shift r.val = (childDisplacement core v exceptional).natAbs) :
    ∃ path : TwoDigitPath (layout.allocation.batchDigit (m := 12 * (I / B))),
      path.first = layout.allocation.batchFor r true ∧ path.second = layout.allocation.batchFor r false ∧
      path.orientation = (childDisplacement core v exceptional).sign ∧
      ∀ values : Batch core layout → ℤ,
        let x := integerLabel core layout values v.val
        let y := x + integerLabel core layout values (O.parent v)
        path.start.eval values = (if v.val ∈ core.providers then 2 * x else x - if exceptional then Q else 0) ∧
        path.finish.eval values = (if v.val ∈ core.providers then y + x else y) := by
  classical
  let a := layout.allocation
  let displacement := childDisplacement core v exceptional
  let s := displacement.sign
  have hUnit : s = 1 ∨ s = -1 := by
    by_cases h : 0 < displacement
    · exact Or.inl (Int.sign_eq_one_of_pos h)
    · exact Or.inr (Int.sign_eq_neg_one_of_neg (by have : displacement ≠ 0 := hNonzero; omega))
  have hs : s * (shift r.val : ℤ) = displacement := by
    rw [hMagnitude]
    exact Int.sign_mul_natAbs _
  have hDigits : a.batchDigit (a.batchFor (m := 12 * (I / B)) r true) +
      a.batchDigit (a.batchFor (m := 12 * (I / B)) r false) = (shift r.val : ℤ) := by
    rw [a.batchFor_eq_digit, a.batchFor_eq_digit]
    simp [digitOccurrence, negativeDigit]
  have hEnd (p : TwoDigitPath (a.batchDigit (m := 12 * (I / B))))
      (hF : p.first = a.batchFor r true) (hL : p.second = a.batchFor r false) (hO : p.orientation = s)
      (values : Batch core layout → ℤ) : p.finish.eval values = p.start.eval values + displacement := by
    rw [p.eval_finish, hF, hL, hO, hDigits, hs]
  have hParentLabel (values : Batch core layout → ℤ) :
      integerLabel core layout values (O.parent v) = core.fixed.label (O.parent v) := by simp [integerLabel, hParent]
  by_cases hv : v.val ∈ core.providers
  · have hFalse : exceptional = false := by
      cases h : exceptional with
      | false => rfl
      | true => exact (hException h hv).elim
    let pos := vertexSlots core layout ⟨v.val, hv⟩
    let sign : ℤ := if pos.2 then -1 else 1
    let start : ReturnStart (Batch core layout) := .doubled pos.1.1 sign pos.1.2
    have hAvoid (side : Bool) : start.avoids (a.batchFor r side) :=
      (vertexSlots_excludes_start core layout r side (hStarts hFalse) ⟨v.val, hv⟩ (Or.inl rfl)).symm
    let path := a.returnPath r start s hUnit hM hMQ hBound (hAvoid true) (hAvoid false)
    refine ⟨path, rfl, rfl, rfl, fun values => ?_⟩
    let x := integerLabel core layout values v.val
    have hStart : path.start.eval values = 2 * x := by
      change (providerForm a.batchDigit pos.1.1 (2 * sign) pos.1.2 0).eval values = 2 * x
      have hX : x = sign * (values pos.1.1 - if pos.1.2 then a.batchDigit pos.1.1 else 0) := by
        change integerLabel core layout values v.val = _
        rw [integerLabel, dite_eq_left hv] <;> rfl
      rw [providerForm_eval, hX]
      ring
    have hRaw : displacement = core.fixed.label (O.parent v) := by simp [displacement, childDisplacement, adjustedShift, hFalse]
    simp only [hv, ite_true]
    refine ⟨hStart, ?_⟩
    rw [hEnd path rfl rfl rfl values, hStart, hRaw, hParentLabel]
    change 2 * x + core.fixed.label (O.parent v) = x + core.fixed.label (O.parent v) + x
    omega
  · let x₀ := core.fixed.label v.val - ((if exceptional then Q else 0 : ℕ) : ℤ)
    let path := a.returnPath (m := 12 * (I / B)) r (.fixed x₀) s hUnit hM hMQ hBound trivial trivial
    refine ⟨path, rfl, rfl, rfl, fun values => ?_⟩
    have hStart : path.start.eval values = x₀ := by simp [path, ProviderAllocation.returnPath, ReturnStart.form, AffineForm.eval]
    have hChild (values : Batch core layout → ℤ) : integerLabel core layout values v.val = core.fixed.label v.val := by
      simp [integerLabel, hv]
    simp only [hv, ite_false, hChild, hParentLabel]
    refine ⟨hStart, ?_⟩
    rw [hEnd path rfl rfl rfl values, hStart]
    have hCast : ((if exceptional then Q else 0 : ℕ) : ℤ) = (if exceptional then (Q : ℤ) else 0) := by
      cases exceptional <;> rfl
    simp [x₀, hCast, displacement, childDisplacement, adjustedShift] <;> ring

theorem exists_auxiliary_step_return (r : requests) {guard current displacement : ℤ}
    (hGuard : 0 < guard) (hShift : AllowedShift guard displacement)
    (hM : 0 < M) (hMQ : M ≤ Q) (hBound : shift r.val ≤ 2 * Q)
    (hMagnitude : shift r.val = displacement.natAbs) :
    let block := walkBlock guard current displacement
    ∃ path : TwoDigitPath (layout.allocation.batchDigit (m := 12 * (I / B))),
      path.first = layout.allocation.batchFor r true ∧ path.second = layout.allocation.batchFor r false ∧
      path.orientation = -displacement.sign ∧
      ∀ values : Batch core layout → ℤ,
        path.start.eval values = block.source ∧ path.finish.eval values = block.target := by
  let a := layout.allocation
  let block := walkBlock guard current displacement
  have hUnit : -displacement.sign = 1 ∨ -displacement.sign = -1 := by
    by_cases h : 0 < displacement
    · right; rw [Int.sign_eq_one_of_pos h]
    · left; rw [Int.sign_eq_neg_one_of_neg (by have := hShift.1; omega)] <;> norm_num
  let path := a.returnPath (m := 12 * (I / B)) r (.fixed block.source) (-displacement.sign)
    hUnit hM hMQ hBound trivial trivial
  have hSigned : -displacement.sign * (shift r.val : ℤ) = -displacement := by
    rw [hMagnitude, neg_mul, Int.sign_mul_natAbs]
  refine ⟨path, rfl, rfl, rfl, fun values => ?_⟩
  have hFirst : path.start.eval values = block.source := by simp [path, ProviderAllocation.returnPath, ReturnStart.form, AffineForm.eval]
  have hLast : path.finish = (EarlierSite.constant (block.source + -displacement.sign * (shift r.val : ℤ))).form a.batchDigit :=
    a.returnPath_fixed_finish r block.source _ hUnit hM hMQ hBound
  have hDelta := (walkBlock_spec (current := current) hGuard hShift).1
  rw [hSigned] at hLast
  refine ⟨hFirst, ?_⟩
  rw [hLast]
  simp [EarlierSite.form, AffineForm.eval]
  change block.target - block.source = -displacement at hDelta
  change block.source - displacement = block.target
  omega

noncomputable def earlierCoreEndpoint (v : {w : V // w ≠ g}) (exceptional finish : Bool) :
    EarlierSite (Batch core layout) :=
  if hv : v.val ∈ core.providers then
    let pos := vertexSlots core layout ⟨v.val, hv⟩
    .provider pos.1.1 (2 * (if pos.2 then -1 else 1)) pos.1.2 (if finish then core.fixed.label (O.parent v) else 0)
  else .constant (core.fixed.label v.val +
    if finish then core.fixed.label (O.parent v) else -((if exceptional then Q else 0 : ℕ) : ℤ))

theorem core_child_endpoint_forms (v : {w : V // w ≠ g}) (exceptional : Bool)
    (hParent : O.parent v ∉ core.providers) (path : TwoDigitPath (layout.allocation.batchDigit (m := 12 * (I / B))))
    (hEval : ∀ values : Batch core layout → ℤ,
      let x := integerLabel core layout values v.val
      let y := x + integerLabel core layout values (O.parent v)
      path.start.eval values = (if v.val ∈ core.providers then 2 * x else x - if exceptional then Q else 0) ∧
      path.finish.eval values = (if v.val ∈ core.providers then y + x else y)) :
    path.start = (earlierCoreEndpoint core layout v exceptional false).form layout.allocation.batchDigit ∧
      path.finish = (earlierCoreEndpoint core layout v exceptional true).form layout.allocation.batchDigit := by
  constructor <;> apply AffineForm.eq_of_eval_eq <;> intro values
  · rw [(hEval values).1]
    by_cases hv : v.val ∈ core.providers
    · let pos := vertexSlots core layout ⟨v.val, hv⟩
      let sign : ℤ := if pos.2 then -1 else 1
      let magnitude := values pos.1.1 - if pos.1.2 then layout.allocation.batchDigit pos.1.1 else 0
      rw [if_pos hv, earlierCoreEndpoint, dite_eq_left hv, integerLabel, dite_eq_left hv]
      change 2 * (sign * magnitude) = (providerForm layout.allocation.batchDigit pos.1.1 (2 * sign) pos.1.2 0).eval values
      rw [providerForm_eval, add_zero]
      exact (mul_assoc 2 sign magnitude).symm
    · simp [earlierCoreEndpoint, integerLabel, hv, EarlierSite.form, AffineForm.eval, sub_eq_add_neg]
  · rw [(hEval values).2]
    by_cases hv : v.val ∈ core.providers
    · let pos := vertexSlots core layout ⟨v.val, hv⟩
      let sign : ℤ := if pos.2 then -1 else 1
      let magnitude := values pos.1.1 - if pos.1.2 then layout.allocation.batchDigit pos.1.1 else 0
      rw [if_pos hv, earlierCoreEndpoint, dite_eq_left hv]
      simp only [integerLabel, dite_eq_left hv, dite_eq_right hParent]
      change sign * magnitude + core.fixed.label (O.parent v) + sign * magnitude =
        (providerForm layout.allocation.batchDigit pos.1.1 (2 * sign) pos.1.2 (core.fixed.label (O.parent v))).eval values
      rw [providerForm_eval]
      change sign * magnitude + core.fixed.label (O.parent v) + sign * magnitude = 2 * sign * magnitude + core.fixed.label (O.parent v)
      ring
    · simp [earlierCoreEndpoint, integerLabel, hv, hParent, EarlierSite.form, AffineForm.eval]

noncomputable def coreChildRoute (v : {w : V // w ≠ g}) (exceptional : Bool)
    (path : TwoDigitPath (layout.allocation.batchDigit (m := 12 * (I / B)))) (values : Batch core layout → ℤ) : LeafRoute :=
  let x := integerLabel core layout values v.val
  let y := x + integerLabel core layout values (O.parent v)
  if v.val ∈ core.providers then path.providerReturn values x y
  else if exceptional then path.exceptionalReturn values x else path.leafRoute values

theorem coreChildRoute_inventory (v : {w : V // w ≠ g}) (exceptional : Bool)
    (path : TwoDigitPath (layout.allocation.batchDigit (m := 12 * (I / B)))) (values : Batch core layout → ℤ)
    (hEval : let x := integerLabel core layout values v.val
      let y := x + integerLabel core layout values (O.parent v)
      path.start.eval values = (if v.val ∈ core.providers then 2 * x else x - if exceptional then Q else 0) ∧
      path.finish.eval values = (if v.val ∈ core.providers then y + x else y)) :
    let x := integerLabel core layout values v.val
    let y := x + integerLabel core layout values (O.parent v)
    let route := coreChildRoute core layout v exceptional path values
    let extraSites := if v.val ∈ core.providers then [path.finish.eval values, path.start.eval values]
      else if exceptional then [path.start.eval values] else []
    let extraShifts := if v.val ∈ core.providers then [x, -x] else if exceptional then [(Q : ℤ)] else []
    route.source = y ∧ route.target = x ∧ route.interior.Perm ((path.leafRoute values).interior ++ extraSites) ∧
      (route.arrows.map (fun a => a.2 - a.1)).Perm
        ((path.leafRoute values).arrows.map (fun a => a.2 - a.1) ++ extraShifts) := by
  classical
  let x := integerLabel core layout values v.val
  let y := x + integerLabel core layout values (O.parent v)
  by_cases hv : v.val ∈ core.providers
  · have hStart : path.start.eval values = 2 * x := by simpa [hv, x] using hEval.1
    have hFinish : path.finish.eval values = y + x := by simpa [hv, y, x] using hEval.2
    simp only [coreChildRoute, hv, ite_true]
    obtain ⟨hSource, hTarget, hSites⟩ := path.providerReturn_roles values x y
    refine ⟨hSource, hTarget, ?_, ?_⟩
    · rw [hSites]
      exact List.perm_middle.symm
    · rw [path.providerReturn_shifts values hStart hFinish]
      exact List.perm_middle.symm
  · cases exceptional
    · have hSource : path.finish.eval values = y := by simpa [hv, y, x] using hEval.2
      have hTarget : path.start.eval values = x := by simpa [hv, x] using hEval.1
      simp only [coreChildRoute, hv, ite_false, Bool.false_eq_true]
      exact ⟨hSource, hTarget, by simp, by simp⟩
    · have hStart : path.start.eval values = x - Q := by simpa [hv, x] using hEval.1
      have hSource : path.finish.eval values = y := by simpa [hv, y, x] using hEval.2
      simp only [coreChildRoute, hv, ite_false, ite_true]
      obtain ⟨hS, hT, hI⟩ := path.exceptionalReturn_roles values x
      exact ⟨hS.trans hSource, hT, List.Perm.of_eq hI, List.Perm.of_eq (path.exceptionalReturn_shifts values hStart)⟩

end ProviderLayout

end HarmoniousTrees.Compact.ReservoirCoreSetup
