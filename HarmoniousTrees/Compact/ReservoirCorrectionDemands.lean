module

public import HarmoniousTrees.Compact.ReservoirRouteDemands
public import HarmoniousTrees.Compact.ReservoirLeafSelection

@[expose] public section

/-! Identify the two opposite extension shifts of every doubled provider
child with the two actual provider leaf demands. -/

namespace HarmoniousTrees.Compact.ReservoirCoreSetup.RequestSeed

open GroupedRankPairs ProviderLayout

variable {V U : Type*} [Fintype V] [DecidableEq V] {G : SimpleGraph V}
  [Fintype G.edgeSet] [DecidableRel G.Adj] {g : V}
variable {O : RootedOrientation G g} {hTree : G.IsTree}
variable {hubs candidates : Finset V} {hubLabel : V → ℤ} {Q I B : ℕ}
variable {rank : {v : V // v ∉ hubs} ≃ Rank I}
variable (core : ReservoirCoreSetup O hTree hubs candidates hubLabel (Q : ℤ) I B rank)
variable {available : V → Finset U} (seed : core.RequestSeed available)

noncomputable def doubledProvider : (routedDoubled core seed) ↪ core.providers :=
  ⟨fun v => ⟨v.val.val, (Finset.mem_filter.mp v.property).2⟩,
    fun _ _ h => Subtype.ext (Subtype.ext (congrArg (fun v : core.providers => v.val) h))⟩

noncomputable def extendedProviders : Finset core.providers :=
  (routedDoubled core seed).attach.map (doubledProvider core seed)

noncomputable def extendedProviderEquiv : routedDoubled core seed ≃ extendedProviders core seed := by
  let toProvider (v : routedDoubled core seed) : extendedProviders core seed :=
    ⟨doubledProvider core seed v, Finset.mem_map.mpr ⟨v, Finset.mem_attach _ _, rfl⟩⟩
  refine Equiv.ofBijective toProvider ⟨fun _ _ h => (doubledProvider core seed).injective (congrArg (fun w : extendedProviders core seed => w.val) h), ?_⟩
  intro w
  obtain ⟨v, _, hv⟩ := Finset.mem_map.mp w.property
  exact ⟨v, Subtype.ext hv⟩

@[simp] theorem extendedProviderEquiv_value (v : routedDoubled core seed) :
    (extendedProviderEquiv core seed v).val.val = v.val.val := rfl

noncomputable def correctionKeys : List (ProviderOpposite.Demand (extendedProviders core seed)) :=
  (routedDoubled core seed).attach.toList.flatMap
    (fun v => [(extendedProviderEquiv core seed v, false), (extendedProviderEquiv core seed v, true)])

theorem correctionKeys_exact : (correctionKeys core seed).Nodup ∧ ∀ d, d ∈ correctionKeys core seed := by
  let e := extendedProviderEquiv core seed
  refine ⟨List.nodup_flatMap.mpr ⟨?_, ?_⟩, ?_⟩
  · intro v _
    simp
  · apply (Finset.nodup_toList (routedDoubled core seed).attach).imp
    intro v w hn
    apply List.disjoint_left.mpr
    intro x hx hy
    have hFirst : x.1 = e v := by
      have h : x = (e v, false) ∨ x = (e v, true) := by simpa using hx
      exact h.elim (congrArg Prod.fst) (congrArg Prod.fst)
    have hSecond : x.1 = e w := by
      have h : x = (e w, false) ∨ x = (e w, true) := by simpa using hy
      exact h.elim (congrArg Prod.fst) (congrArg Prod.fst)
    exact hn (e.injective (hFirst.symm.trans hSecond))
  · rintro ⟨v, s⟩
    obtain ⟨j, rfl⟩ := e.surjective v
    refine List.mem_flatMap.mpr ⟨j, Finset.mem_toList.mpr (Finset.mem_attach _ _), ?_⟩
    cases s <;> simp [e]

theorem correctionKeys_shifts {M : ℕ} (layout : RequestLayout core seed M) [Nonempty (Batch core layout)]
    (values : Batch core layout → ℤ) :
    let label := integerLabel core layout values
    let parent := ProviderOpposite.extensionParent (vertexSlots core layout) (extendedProviders core seed)
    (correctionKeys core seed).map (fun d => label (parent d).val) =
      ((routedDoubled core seed).attach.toList.flatMap (fun v => [label v.val.val, -label v.val.val])) := by
  intro label parent
  change (((routedDoubled core seed).attach.toList.flatMap
    (fun v => [(extendedProviderEquiv core seed v, false), (extendedProviderEquiv core seed v, true)])).map
    (fun d => label (parent d).val)) = _
  rw [List.map_flatMap]
  apply List.flatMap_congr
  intro v _
  let p := extendedProviderEquiv core seed v
  have hOpp : label (ProviderOpposite.opposite (vertexSlots core layout) p.val).val = -label p.val.val := by
    have h := integerLabel_eq_coreLabel core layout values
    change integerLabel core layout values _ = -integerLabel core layout values _
    rw [h]
    exact ProviderOpposite.opposite_label _ _ _ _ _
  change [label p.val.val, label (ProviderOpposite.opposite (vertexSlots core layout) p.val).val] =
    [label v.val.val, -label v.val.val]
  simpa only [hOpp, p, extendedProviderEquiv_value]

private theorem attach_values_perm {A : Type*} [DecidableEq A] (s : Finset A) :
    (s.attach.toList.map Subtype.val).Perm s.toList := by
  refine (List.perm_ext_iff_of_nodup ((Finset.nodup_toList _).map Subtype.val_injective) (Finset.nodup_toList _)).mpr ?_
  intro x
  simp only [Finset.mem_toList, List.mem_map, Finset.mem_attach, true_and]
  exact ⟨fun ⟨v, hv⟩ => hv ▸ v.property, fun hx => ⟨⟨x, hx⟩, rfl⟩⟩

private theorem flatMap_filter_perm {A C : Type*} [DecidableEq A] (s : Finset A) (p : A → Prop) [DecidablePred p]
    (f : A → List C) :
    (s.toList.flatMap (fun x => if p x then f x else [])).Perm ((s.filter p).toList.flatMap f) := by
  have hFilter (xs : List A) : xs.flatMap (fun x => if p x then f x else []) = (xs.filter (fun x => decide (p x))).flatMap f := by
    induction xs with
    | nil => rfl
    | cons x xs ih => by_cases h : p x <;> simp [h, ih]
  rw [hFilter]
  apply List.Perm.flatMap_right
  refine (List.perm_ext_iff_of_nodup ((Finset.nodup_toList _).filter _) (Finset.nodup_toList _)).mpr ?_
  intro x
  simp

theorem reservoir_correction_shift_inventory {M : ℕ} (layout : RequestLayout core seed M) [Nonempty (Batch core layout)]
    (hg : g ∈ hubs) (values : Batch core layout → ℤ) :
    let label := integerLabel core layout values
    let parent := ProviderOpposite.extensionParent (vertexSlots core layout) (extendedProviders core seed)
    ((routedChildren core seed).attach.toList.flatMap (fun v => childCorrections core label v.val)).Perm
      ((correctionKeys core seed).map (fun d => label (parent d).val) ++ List.replicate (routedExceptional core seed).card (Q : ℤ)) := by
  classical
  intro label parent
  let c := routedChildren core seed
  let d := routedDoubled core seed
  let e := routedExceptional core seed
  let provider (v : {w : V // w ≠ g}) := if v.val ∈ core.providers then [label v.val, -label v.val] else []
  let exception (v : {w : V // w ≠ g}) := if v.val ∈ core.exceptionalVertices then [(Q : ℤ)] else []
  have hEach (v : {w : V // w ≠ g}) : childCorrections core label v = provider v ++ exception v := by
    by_cases h : v.val ∈ core.providers
    · have hn : v.val ∉ core.exceptionalVertices := fun he => Finset.disjoint_left.mp (core.exceptional_not_marked hg)
        he (Finset.mem_insert_of_mem h)
      simp [childCorrections, provider, exception, h, hn]
    · simp [childCorrections, provider, exception, h]
  have hC := (attach_values_perm c).flatMap_right (childCorrections core label)
  rw [List.flatMap_map] at hC
  refine hC.trans ?_
  rw [show childCorrections core label = fun v => provider v ++ exception v from funext hEach]
  refine (List.flatMap_append_perm c.toList provider exception).symm.trans ?_
  have hD := flatMap_filter_perm c (fun v => v.val ∈ core.providers) (fun v => [label v.val, -label v.val])
  have hE := flatMap_filter_perm c (fun v => v.val ∈ core.exceptionalVertices) (fun _ => [(Q : ℤ)])
  refine (hD.append hE).trans ?_
  have hD' := ((attach_values_perm d).flatMap_right (fun v => [label v.val, -label v.val])).symm
  rw [List.flatMap_map] at hD'
  have hD'' := correctionKeys_shifts core seed layout values
  change _ = d.attach.toList.flatMap (fun v => [label v.val.val, -label v.val.val]) at hD''
  have hE'' : e.toList.flatMap (fun _ => [(Q : ℤ)]) = List.replicate e.card (Q : ℤ) := by
    rw [← Finset.length_toList]
    generalize e.toList = xs
    induction xs with
    | nil => rfl
    | cons v vs ih => simp [ih, List.replicate_succ]
  simpa only [d, e, routedDoubled, routedExceptional, hE''] using (hD'.trans (.of_eq hD''.symm)).append (.of_eq hE'')

end HarmoniousTrees.Compact.ReservoirCoreSetup.RequestSeed
