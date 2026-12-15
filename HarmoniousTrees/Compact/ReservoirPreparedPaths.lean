module

public import HarmoniousTrees.Compact.ReservoirRequestSeed

@[expose] public section

/-! Assemble both orientations of every actual return request, including its
core-core or core-auxiliary partner. -/

namespace HarmoniousTrees.Compact.ReservoirCoreSetup.RequestSeed

open GroupedRankPairs

variable {V Leaf : Type*} [Fintype V] [DecidableEq V] {G : SimpleGraph V}
  [Fintype G.edgeSet] [DecidableRel G.Adj] {g : V}
variable {O : RootedOrientation G g} {hTree : G.IsTree}
variable {hubs candidates : Finset V} {hubLabel : V → ℤ} {Q I B : ℕ}
variable {rank : {v : V // v ∉ hubs} ≃ Rank I}
variable (core : ReservoirCoreSetup O hTree hubs candidates hubLabel (Q : ℤ) I B rank)
variable {available : V → Finset Leaf} (seed : core.RequestSeed available)

variable {M : ℕ} (layout : RequestLayout core seed M)

noncomputable abbrev Path := TwoDigitPath (layout.allocation.batchDigit (m := 12 * (I / B)))

abbrev CoreEndpointSpec (v : {w : V // w ≠ g}) (path : Path core seed layout) : Prop :=
  ∀ values : ProviderLayout.Batch core layout → ℤ,
    let x := ProviderLayout.integerLabel core layout values v.val
    let y := x + ProviderLayout.integerLabel core layout values (O.parent v)
    let exceptional := decide (v.val ∈ core.exceptionalVertices)
    path.start.eval values = (if v.val ∈ core.providers then 2 * x else x - if exceptional then Q else 0) ∧
      path.finish.eval values = (if v.val ∈ core.providers then y + x else y)

abbrev AuxiliaryEndpointSpec (guard initial : ℤ) (i : Fin (unmatched core seed).length) (path : Path core seed layout) : Prop :=
  ∀ values : ProviderLayout.Batch core layout → ℤ,
    let entry := auxiliaryEntry core seed guard initial i
    let block := walkBlock guard entry.1 entry.2
    path.start.eval values = block.source ∧ path.finish.eval values = block.target

structure PreparedPaths (guard initial : ℤ) where
  path : RequestIndex core seed → Bool → Path core seed layout
  firstBatch : ∀ i s, (path i s).first = layout.allocation.batchFor ⟨i, Finset.mem_univ _⟩ true
  secondBatch : ∀ i s, (path i s).second = layout.allocation.batchFor ⟨i, Finset.mem_univ _⟩ false
  opposite : ∀ i, (path i false).orientation = -(path i true).orientation
  firstCore : ∀ i, CoreEndpointSpec core seed layout (requests core seed)[i.val].first (path i true)
  secondCore : ∀ i v, (requests core seed)[i.val].second = some v → CoreEndpointSpec core seed layout v (path i false)
  auxiliary : ∀ j, AuxiliaryEndpointSpec core seed layout guard initial j (path (auxiliaryRequest core seed j) false)

theorem exists_prepared_paths (hg : g ∈ hubs) (hQ : 0 < Q) (hM : 0 < M) (hMQ : M ≤ Q)
    {guard : ℤ} (hGuard : 0 < guard) (initial : ℤ)
    (hHub : ∀ v ∈ hubs, v ≠ g → -guard < core.fixed.label v)
    (hSort : Antitone (rankedCoreWeights O available rank)) : Nonempty (PreparedPaths core seed layout guard initial) := by
  classical
  let rs := requests core seed
  let aux := CoreReturnRequest.auxiliaryRequestEquiv (matched core seed) (unmatched core seed)
  obtain ⟨first, hFirst⟩ := core.exists_primary_request_paths rs hg hQ layout hM hMQ (first_parent_fixed core seed hg)
  have hAux (j : Fin (unmatched core seed).length) : ∃ p : Path core seed layout,
      p.first = layout.allocation.batchFor ⟨auxiliaryRequest core seed j, Finset.mem_univ _⟩ true ∧
      p.second = layout.allocation.batchFor ⟨auxiliaryRequest core seed j, Finset.mem_univ _⟩ false ∧
      p.orientation = -(auxiliaryEntry core seed guard initial j).2.sign ∧
      AuxiliaryEndpointSpec core seed layout guard initial j p :=
    exists_auxiliary_request_path core seed hg hQ layout hM hMQ hGuard initial hHub hSort j
  choose lastAux hLastAux using hAux
  have hSecondary (i : RequestIndex core seed) : ∃ p : Path core seed layout,
      p.first = layout.allocation.batchFor ⟨i, Finset.mem_univ _⟩ true ∧
      p.second = layout.allocation.batchFor ⟨i, Finset.mem_univ _⟩ false ∧
      p.orientation = -(first i).orientation ∧
      (∀ v, rs[i.val].second = some v → CoreEndpointSpec core seed layout v p) ∧
      (∀ j, auxiliaryRequest core seed j = i → AuxiliaryEndpointSpec core seed layout guard initial j p) := by
    by_cases hExists : rs[i.val].second ≠ none
    · obtain ⟨v, h⟩ := Option.ne_none_iff_exists'.mp hExists
      have hOpp := secondary_opposite core seed hg i v h
      obtain ⟨p, hA, hB, hSign, hCore⟩ := core.exists_secondary_core_request_path rs hg hQ layout hM hMQ i v h
        hOpp.1 hOpp.2.1 hOpp.2.2
      refine ⟨p, hA, hB, hSign.trans (congrArg Neg.neg (hFirst i).2.2.1.symm), ?_, ?_⟩
      · intro w hw
        have he : w = v := Option.some.inj (hw.symm.trans h)
        exact he.symm ▸ hCore
      · intro j hj
        have hNone : rs[i.val].second = none := hj ▸ (aux j).property
        exact (Option.some_ne_none _ (h.symm.trans hNone)).elim
    · have h : rs[i.val].second = none := not_not.mp hExists
      let j := aux.symm ⟨i, h⟩
      have hj : auxiliaryRequest core seed j = i := congrArg Subtype.val (aux.apply_symm_apply ⟨i, h⟩)
      have hChild : rs[i.val].first = (unmatched core seed)[j.val] := by
        have he := CoreReturnRequest.auxiliaryRequestEquiv_child (matched core seed) (unmatched core seed) j
        change rs[(auxiliaryRequest core seed j).val].first = _ at he
        have hGet := congrArg (fun k : RequestIndex core seed => (rs[k.val]'k.isLt).first) hj
        exact hGet.symm.trans he
      have hEntry := auxiliaryEntry_shift core seed guard initial j
      have hOrientation : (first i).orientation = (auxiliaryEntry core seed guard initial j).2.sign := by
        rw [(hFirst i).2.2.1, hEntry, ← hChild]
      obtain ⟨hA, hB, hSign, hEnd⟩ := hLastAux j
      refine ⟨lastAux j, hj ▸ hA, hj ▸ hB, hSign.trans (congrArg Neg.neg hOrientation.symm), ?_, ?_⟩
      · intro v hv
        exact (Option.some_ne_none _ (hv.symm.trans h)).elim
      · intro k hk
        have he : aux k = aux j := Subtype.ext (hk.trans hj.symm)
        exact (aux.injective he).symm ▸ hEnd
  choose last hLast using hSecondary
  let paths (i : RequestIndex core seed) (b : Bool) := if b then first i else last i
  refine ⟨⟨paths, ?_, ?_, ?_, ?_, ?_, ?_⟩⟩
  · intro i s
    cases s
    · exact (hLast i).1
    · exact (hFirst i).1
  · intro i s
    cases s
    · exact (hLast i).2.1
    · exact (hFirst i).2.1
  · exact fun i => (hLast i).2.2.1
  · exact fun i => (hFirst i).2.2.2
  · exact fun i v h => (hLast i).2.2.2.1 v h
  · exact fun j => (hLast (auxiliaryRequest core seed j)).2.2.2.2 j rfl

end HarmoniousTrees.Compact.ReservoirCoreSetup.RequestSeed
