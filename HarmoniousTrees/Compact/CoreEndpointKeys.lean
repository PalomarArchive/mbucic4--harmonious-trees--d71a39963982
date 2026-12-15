module

public import HarmoniousTrees.Compact.GraphEarlier
public import HarmoniousTrees.Compact.ReservoirRequestLayout

@[expose] public section

/-! Each actual return endpoint has a key in the common table of earlier sites. -/

namespace HarmoniousTrees.Compact.ReservoirCoreSetup.ProviderLayout

open RankedAffine GroupedRankPairs

variable {V R : Type*} [Fintype V] [DecidableEq V] [DecidableEq R]
variable {G : SimpleGraph V} [Fintype G.edgeSet] [DecidableRel G.Adj] {g : V}
variable {O : RootedOrientation G g} {hTree : G.IsTree}
variable {hubs candidates : Finset V} {hubLabel : V → ℤ} {Q I B : ℕ}
variable {rank : {v : V // v ∉ hubs} ≃ Rank I}
variable (core : ReservoirCoreSetup O hTree hubs candidates hubLabel (Q : ℤ) I B rank)
variable {requests : Finset R} {shift : R → ℕ} {M : ℕ} {starts : R → Finset V}
variable (layout : core.ProviderLayout requests shift M starts)
variable [Nonempty (Batch core layout)]

abbrev Child := {v : V // v ≠ g}

noncomputable abbrev placement : ProviderTags V (Batch core layout) := ProviderTags.fromSlots (vertexSlots core layout)

structure EndpointDomain (exceptional doubled : Finset (Child (g := g))) where
  child : Child (g := g)
  parentAway : O.parent child ≠ g
  exception : child.val ∈ core.exceptionalVertices → child ∈ exceptional
  provider : child.val ∈ core.providers → child ∈ doubled

noncomputable def coreEndpointKey {exceptional doubled : Finset (Child (g := g))} (walk : List ℤ)
    (p : EndpointDomain core exceptional doubled) (finish : Bool) :
    EarlierKey (G := G) exceptional doubled walk :=
  if hp : p.child.val ∈ core.providers then .inr (.provider ⟨p.child, p.provider hp⟩ finish)
  else if finish then .inl ⟨.inr (O.edgeFromChild p.child), mem_key_right.mpr (O.child_in_rankedEdges p.parentAway)⟩
  else if he : p.child.val ∈ core.exceptionalVertices then .inr (.exception ⟨p.child, p.exception he⟩)
  else .inl ⟨.inl p.child.val, mem_key_left.mpr (Finset.mem_univ _)⟩

theorem coreEndpointKey_injective {exceptional doubled : Finset (Child (g := g))} (walk : List ℤ) (finish : Bool) :
    Function.Injective (fun p : EndpointDomain core exceptional doubled => coreEndpointKey core walk p finish) := by
  classical
  intro a b h
  suffices hChild : a.child = b.child by cases a; cases b; cases hChild; rfl
  change coreEndpointKey core walk a finish = coreEndpointKey core walk b finish at h
  unfold coreEndpointKey at h
  by_cases ha : a.child.val ∈ core.providers
  · rw [dite_eq_left ha] at h
    by_cases hb : b.child.val ∈ core.providers
    · rw [dite_eq_left hb] at h
      exact congrArg Subtype.val (ExtraSite.provider.inj (Sum.inr.inj h)).1
    · rw [dite_eq_right hb] at h
      cases finish
      · simp only [Bool.false_eq_true, ite_false] at h
        split at h <;> cases h
      · simp only [ite_true] at h
        cases h
  · rw [dite_eq_right ha] at h
    by_cases hb : b.child.val ∈ core.providers
    · rw [dite_eq_left hb] at h
      cases finish
      · simp only [Bool.false_eq_true, ite_false] at h
        split at h <;> cases h
      · simp only [ite_true] at h
        cases h
    · rw [dite_eq_right hb] at h
      cases finish
      · simp only [Bool.false_eq_true, ite_false] at h
        by_cases he : a.child.val ∈ core.exceptionalVertices <;> by_cases hf : b.child.val ∈ core.exceptionalVertices
        · rw [dite_eq_left he, dite_eq_left hf] at h
          exact congrArg Subtype.val (ExtraSite.exception.inj (Sum.inr.inj h))
        · rw [dite_eq_left he, dite_eq_right hf] at h
          cases h
        · rw [dite_eq_right he, dite_eq_left hf] at h
          cases h
        · rw [dite_eq_right he, dite_eq_right hf] at h
          exact Subtype.ext (Sum.inl.inj (congrArg Subtype.val (Sum.inl.inj h)))
      · simp only [ite_true] at h
        exact O.edgeFromChild_injective (Sum.inr.inj (congrArg Subtype.val (Sum.inl.inj h)))

theorem coreEndpointKey_agrees {exceptional doubled : Finset (Child (g := g))} (walk : List ℤ)
    (p : EndpointDomain core exceptional doubled) (hParent : O.parent p.child ∉ core.providers) (finish : Bool) :
    core.graphEarlier exceptional doubled walk (placement core layout) (coreEndpointKey core walk p finish) =
      earlierCoreEndpoint core layout p.child (decide (p.child.val ∈ core.exceptionalVertices)) finish := by
  classical
  by_cases hp : p.child.val ∈ core.providers
  · rw [coreEndpointKey, dite_eq_left hp, earlier_doubled_value, earlierCoreEndpoint, dite_eq_left hp]
    simp [placement, ProviderTags.fromSlots, hp]
  · rw [coreEndpointKey, dite_eq_right hp, earlierCoreEndpoint, dite_eq_right hp]
    cases finish
    · by_cases he : p.child.val ∈ core.exceptionalVertices
      · simp [he, earlier_exceptional_value, sub_eq_add_neg]
      · simp only [Bool.false_eq_true, ite_false, dite_eq_right he, decide_eq_false he, Nat.cast_zero, neg_zero, add_zero]
        exact core.earlier_vertex_constant (placement core layout) hp
    · simp only [ite_true]
      exact core.earlier_child_colour_constant (placement core layout) p.child hp hParent

theorem coreEndpointKey_ne_walk {exceptional doubled : Finset (Child (g := g))} (walk : List ℤ)
    (p : EndpointDomain core exceptional doubled) (finish : Bool) (i : Fin walk.length) :
    coreEndpointKey core walk p finish ≠ .inr (.walk i) := by
  classical
  intro h
  unfold coreEndpointKey at h
  split at h
  · cases h
  · split at h
    · cases h
    · split at h <;> cases h

theorem constant_core_endpoint_data (v : Child (g := g)) (exceptional : Bool)
    (hCoeff : ((earlierCoreEndpoint core layout v exceptional false).form layout.allocation.batchDigit).coeff = 0) :
    v.val ∉ core.providers ∧
      ((earlierCoreEndpoint core layout v exceptional false).form layout.allocation.batchDigit).constant =
        core.fixed.label v.val - (if exceptional then (Q : ℤ) else 0) ∧
      ((earlierCoreEndpoint core layout v exceptional true).form layout.allocation.batchDigit).constant =
        core.fixed.label v.val + core.fixed.label (O.parent v) := by
  classical
  have hv : v.val ∉ core.providers := by
    intro hm
    let slot := vertexSlots core layout ⟨v.val, hm⟩
    rw [earlierCoreEndpoint, dite_eq_left hm] at hCoeff
    have he := congrFun hCoeff slot.1.1
    change (if slot.1.1 = slot.1.1 then 2 * (if slot.2 then (-1 : ℤ) else 1) else 0) = 0 at he
    cases hSide : slot.2 <;> simp [hSide] at he
  refine ⟨hv, ?_, ?_⟩ <;> simp [earlierCoreEndpoint, hv, EarlierSite.form, sub_eq_add_neg]

theorem constant_actual_core_endpoints (v : Child (g := g)) (exceptional : Bool)
    (hParent : O.parent v ∉ core.providers) (path : TwoDigitPath (layout.allocation.batchDigit (m := 12 * (I / B))))
    (hEval : ∀ values : Batch core layout → ℤ,
      let x := integerLabel core layout values v.val
      let y := x + integerLabel core layout values (O.parent v)
      path.start.eval values = (if v.val ∈ core.providers then 2 * x else x - if exceptional then Q else 0) ∧
      path.finish.eval values = (if v.val ∈ core.providers then y + x else y))
    (hCoeff : path.start.coeff = 0) :
    v.val ∉ core.providers ∧
      path.start.constant = core.fixed.label v.val - (if exceptional then (Q : ℤ) else 0) ∧
      path.finish.constant = core.fixed.label v.val + core.fixed.label (O.parent v) := by
  obtain ⟨ha, hb⟩ := core_child_endpoint_forms core layout v exceptional hParent path hEval
  rw [ha] at hCoeff
  rw [ha, hb]
  exact constant_core_endpoint_data core layout v exceptional hCoeff

end HarmoniousTrees.Compact.ReservoirCoreSetup.ProviderLayout
