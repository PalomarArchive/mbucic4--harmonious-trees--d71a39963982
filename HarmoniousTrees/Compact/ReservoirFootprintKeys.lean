module

public import HarmoniousTrees.Compact.ReservoirCoreRoutes

@[expose] public section

/-! Enumerate the earlier site keys used by the reservoir footprint. -/

namespace HarmoniousTrees.Compact.ReservoirCoreSetup.RequestSeed

open GroupedRankPairs ProviderLayout RankedAffine

variable {V Leaf : Type*} [Fintype V] [DecidableEq V] {G : SimpleGraph V}
  [Fintype G.edgeSet] [DecidableRel G.Adj] {g : V}
variable {O : RootedOrientation G g} {hTree : G.IsTree}
variable {hubs candidates : Finset V} {hubLabel : V → ℤ} {Q I B : ℕ}
variable {rank : {v : V // v ∉ hubs} ≃ Rank I}
variable (core : ReservoirCoreSetup O hTree hubs candidates hubLabel (Q : ℤ) I B rank)
variable {available : V → Finset Leaf} (seed : core.RequestSeed available)
variable {M : ℕ} (layout : RequestLayout core seed M)

noncomputable def baseFootprintKeys (_core : ReservoirCoreSetup O hTree hubs candidates hubLabel (Q : ℤ) I B rank) :
    List (CoreSites G g) :=
  let k (v : V) : CoreSites G g := ⟨.inl v, mem_key_left.mpr (Finset.mem_univ v)⟩
  (k g :: O.rootChildren.map (k ∘ Subtype.val) ++ O.otherChildren.map (k ∘ Subtype.val)) ++
    O.otherChildren.attach.map (fun d => ⟨.inr (O.edgeFromChild d.val), mem_key_right.mpr
      (O.child_in_rankedEdges ((Finset.mem_filter.mp (Finset.mem_toList.mp d.property)).2))⟩)

noncomputable def walkFootprintKeys (guard : ℤ) :
    List (ExtraSite (routedExceptional core seed) (routedDoubled core seed) (Fin (earlierWalk core seed guard).length)) :=
  List.ofFn ExtraSite.walk

noncomputable def correctionFootprintKeys (guard : ℤ) (v : routedChildren core seed) :
    List (ExtraSite (routedExceptional core seed) (routedDoubled core seed) (Fin (earlierWalk core seed guard).length)) :=
  if hp : v.val.val ∈ core.providers then
    let k : routedDoubled core seed := ⟨v.val, Finset.mem_filter.mpr ⟨v.property, hp⟩⟩
    [.provider k true, .provider k false]
  else if he : v.val.val ∈ core.exceptionalVertices then
    [.exception ⟨v.val, Finset.mem_filter.mpr ⟨v.property, he⟩⟩]
  else []

noncomputable def earlierFootprintKeys (guard : ℤ) : List (ActualOldKey core seed guard) :=
  (baseFootprintKeys core).map Sum.inl ++ ((walkFootprintKeys core seed guard ++
    (routedChildren core seed).attach.toList.flatMap (correctionFootprintKeys core seed guard)).map Sum.inr)

theorem baseFootprint_values [Nonempty (Batch core layout)] (hg : g ∈ hubs) (guard : ℤ)
    (values : Batch core layout → ℤ) (hZero : integerLabel core layout values g = 0) :
    let label := integerLabel core layout values
    let eval (k) := ((actualEarlier core seed layout guard k).form layout.allocation.batchDigit).eval values
    ((baseFootprintKeys core).map (eval ∘ Sum.inl)) =
      0 :: (O.rootChildren.map (label ∘ Subtype.val) ++ (O.otherChildren.map (label ∘ Subtype.val) ++
        O.otherChildren.map (O.childColour label))) := by
  intro label eval
  have hKey (k : CoreSites G g) : eval (.inl k) = keyValue label k.val := by
    change ((core.graphEarlier _ _ _ (placement core layout) (.inl k)).form layout.allocation.batchDigit).eval values = _
    rw [graphEarlier_core_eval core hg, ← integerLabel_eq_coreLabel core layout values]
  have hEdge (d : {w : {v : V // v ≠ g} // w ∈ O.otherChildren}) :
      edgeSum label (O.edgeFromChild d.val).val = O.childColour label d.val := rfl
  change label g = 0 at hZero
  unfold baseFootprintKeys
  simp only [List.map_append, List.map_cons, List.map_map, Function.comp_def, hKey, keyValue, Sum.elim_inl,
    Sum.elim_inr, hZero, List.cons_append, List.append_assoc, hEdge, List.attach_map_val]

theorem walkFootprint_values [Nonempty (Batch core layout)] (guard : ℤ) (values : Batch core layout → ℤ) :
    let eval (k) := ((actualEarlier core seed layout guard k).form layout.allocation.batchDigit).eval values
    (walkFootprintKeys core seed guard).map (eval ∘ Sum.inr) = earlierWalk core seed guard := by
  intro eval
  let walk := earlierWalk core seed guard
  have he (i : Fin walk.length) : eval (.inr (.walk i)) = walk[i.val] := by
    change ((EarlierSite.constant walk[i.val]).form layout.allocation.batchDigit).eval values = _
    simp [EarlierSite.form, AffineForm.eval]
  simp only [walkFootprintKeys, List.map_ofFn, Function.comp_def, he]
  exact List.ofFn_getElem

theorem correctionFootprint_values [Nonempty (Batch core layout)] (hg : g ∈ hubs) {guard : ℤ}
    (paths : PreparedPaths core seed layout guard (-50 * Q)) (values : Batch core layout → ℤ)
    (v : routedChildren core seed) :
    let eval (k) := ((actualEarlier core seed layout guard k).form layout.allocation.batchDigit).eval values
    let p := coreReturnPath core seed layout paths v
    (correctionFootprintKeys core seed guard v).map (eval ∘ Sum.inr) =
      if v.val.val ∈ core.providers then [p.finish.eval values, p.start.eval values]
      else if v.val.val ∈ core.exceptionalVertices then [p.start.eval values] else [] := by
  classical
  intro eval p
  let walk := earlierWalk core seed guard
  obtain ⟨hP, hAway⟩ := parent_fixed core seed hg (List.mem_toFinset.mp v.property)
  let domain : EndpointDomain core (routedExceptional core seed) (routedDoubled core seed) :=
    ⟨v.val, hAway, fun he => Finset.mem_filter.mpr ⟨v.property, he⟩, fun hp => Finset.mem_filter.mpr ⟨v.property, hp⟩⟩
  have hForms := core_child_endpoint_forms core layout v.val (decide (v.val.val ∈ core.exceptionalVertices)) hP p
    (preparedPath_coreEndpoints core seed layout paths (coreReturnIndex core seed v) v.val (coreReturnIndex_owner core seed v))
  have hKey (finish : Bool) : eval (coreEndpointKey core walk domain finish) =
      (if finish then p.finish else p.start).eval values := by
    change ((core.graphEarlier _ _ walk (placement core layout) (coreEndpointKey core walk domain finish)).form
      layout.allocation.batchDigit).eval values = _
    rw [coreEndpointKey_agrees core layout walk domain hP finish]
    cases finish
    · exact congrArg (fun f => f.eval values) hForms.1.symm
    · exact congrArg (fun f => f.eval values) hForms.2.symm
  by_cases hp : v.val.val ∈ core.providers
  · rw [correctionFootprintKeys, dite_eq_left hp, if_pos hp]
    have hTrue := hKey true
    have hFalse := hKey false
    rw [coreEndpointKey, dite_eq_left hp] at hTrue hFalse
    simp only [List.map_cons, List.map_nil, Function.comp_apply]
    rw [hTrue, hFalse]
    rfl
  · rw [correctionFootprintKeys, dite_eq_right hp, if_neg hp]
    by_cases he : v.val.val ∈ core.exceptionalVertices
    · rw [dite_eq_left he, if_pos he]
      have hFalse := hKey false
      simp only [coreEndpointKey, domain, dite_eq_right hp, Bool.false_eq_true, ite_false, dite_eq_left he] at hFalse
      exact congrArg (fun z => [z]) hFalse
    · rw [dite_eq_right he, if_neg he]
      rfl

private def correctionChild {exceptional doubled : Finset {v : V // v ≠ g}} {Walk : Type*} :
    ExtraSite exceptional doubled Walk → Option {v : V // v ≠ g}
  | .exception v => some v.val
  | .provider v _ => some v.val
  | .walk _ => none

theorem earlierFootprintKeys_nodup [Nonempty (Batch core layout)] (hg : g ∈ hubs) (guard : ℤ)
    (values : Batch core layout → ℤ)
    (hVal : Function.Injective (fun k => ((actualEarlier core seed layout guard k).form layout.allocation.batchDigit).eval values)) :
    (earlierFootprintKeys core seed guard).Nodup := by
  classical
  let eval (k) := ((actualEarlier core seed layout guard k).form layout.allocation.batchDigit).eval values
  have hCore := actualEarlier_core_labelled core seed layout hg guard values hVal
  have hBase : (baseFootprintKeys core).Nodup := by
    apply List.Nodup.of_map (eval ∘ Sum.inl)
    rw [baseFootprint_values core seed layout hg guard values hCore.1]
    exact hCore.2.2.2.2.2.2
  have hCorrection (v : routedChildren core seed) : (correctionFootprintKeys core seed guard v).Nodup ∧
      ∀ k ∈ correctionFootprintKeys core seed guard v, correctionChild k = some v.val := by
    unfold correctionFootprintKeys
    split
    · constructor
      · simp [ExtraSite.provider.injEq]
      · intro k hk
        simp only [List.mem_cons, List.not_mem_nil, or_false] at hk
        rcases hk with rfl | rfl <;> rfl
    · split
      · exact ⟨by simp, by intro k hk; cases List.mem_singleton.mp hk; rfl⟩
      · simp
  have hExtras : ((routedChildren core seed).attach.toList.flatMap (correctionFootprintKeys core seed guard)).Nodup := by
    apply List.nodup_flatMap.mpr
    refine ⟨fun v _ => (hCorrection v).1, ?_⟩
    apply (Finset.nodup_toList _).imp
    intro v w hvw
    apply List.disjoint_left.mpr
    intro k hv hw
    exact hvw (Subtype.ext (Option.some.inj (((hCorrection v).2 k hv).symm.trans ((hCorrection w).2 k hw))))
  have hWalk : (walkFootprintKeys core seed guard).Nodup := List.nodup_ofFn_ofInjective (fun _ _ h => ExtraSite.walk.inj h)
  have hBoth : (walkFootprintKeys core seed guard ++ (routedChildren core seed).attach.toList.flatMap
      (correctionFootprintKeys core seed guard)).Nodup := by
    refine List.nodup_append.mpr ⟨hWalk, hExtras, ?_⟩
    intro k hk l hl he
    obtain ⟨i, rfl⟩ := List.mem_ofFn.mp hk
    obtain ⟨v, _, hl⟩ := List.mem_flatMap.mp hl
    have hv := (hCorrection v).2 l hl
    rw [← he] at hv
    cases hv
  refine List.nodup_append.mpr ⟨hBase.map Sum.inl_injective, hBoth.map Sum.inr_injective, ?_⟩
  intro a ha b hb he
  obtain ⟨k, _, rfl⟩ := List.mem_map.mp ha
  obtain ⟨l, _, rfl⟩ := List.mem_map.mp hb
  cases he

end HarmoniousTrees.Compact.ReservoirCoreSetup.RequestSeed
