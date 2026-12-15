module

public import HarmoniousTrees.Compact.ReservoirPreparedPaths

@[expose] public section

/-! Give each of the two return paths in a request its original core child
or its unique auxiliary walk block. -/

namespace HarmoniousTrees.Compact.ReservoirCoreSetup.RequestSeed

open GroupedRankPairs

variable {V Leaf : Type*} [Fintype V] [DecidableEq V] {G : SimpleGraph V}
  [Fintype G.edgeSet] [DecidableRel G.Adj] {g : V}
variable {O : RootedOrientation G g} {hTree : G.IsTree}
variable {hubs candidates : Finset V} {hubLabel : V → ℤ} {Q I B : ℕ}
variable {rank : {v : V // v ∉ hubs} ≃ Rank I}
variable (core : ReservoirCoreSetup O hTree hubs candidates hubLabel (Q : ℤ) I B rank)
variable {available : V → Finset Leaf} (seed : core.RequestSeed available)

noncomputable abbrev PathIndex := RequestIndex core seed × Bool
noncomputable abbrev AuxIndex := Fin (unmatched core seed).length
noncomputable abbrev ReturnOwner := {v : V // v ≠ g} ⊕ AuxIndex core seed

def AtOwner (a : PathIndex core seed) : ReturnOwner core seed → Prop
  | .inl v => (requests core seed)[a.1.val].childAt a.2 = some v
  | .inr j => a.2 = false ∧ auxiliaryRequest core seed j = a.1

theorem exists_path_owner (a : PathIndex core seed) : ∃ x, AtOwner core seed a x := by
  rcases a with ⟨i, side⟩
  cases side
  · cases h : (requests core seed)[i.val].second with
    | none =>
      let equiv := CoreReturnRequest.auxiliaryRequestEquiv (matched core seed) (unmatched core seed)
      refine ⟨.inr (equiv.symm ⟨i, h⟩), rfl, ?_⟩
      exact congrArg Subtype.val (equiv.apply_symm_apply ⟨i, h⟩)
    | some v => exact ⟨.inl v, h⟩
  · exact ⟨.inl (requests core seed)[i.val].first, rfl⟩

noncomputable def pathOwner (a : PathIndex core seed) : ReturnOwner core seed :=
  (exists_path_owner core seed a).choose

theorem pathOwner_has_role (a : PathIndex core seed) : AtOwner core seed a (pathOwner core seed a) :=
  (exists_path_owner core seed a).choose_spec

theorem auxiliaryRequest_injective : Function.Injective (auxiliaryRequest core seed) := by
  intro j k he
  let equiv := CoreReturnRequest.auxiliaryRequestEquiv (matched core seed) (unmatched core seed)
  exact equiv.injective (Subtype.ext he)

theorem pathOwner_unique (a : PathIndex core seed) (x y : ReturnOwner core seed)
    (hx : AtOwner core seed a x) (hy : AtOwner core seed a y) : x = y := by
  have hNo (v : {w : V // w ≠ g}) (j : AuxIndex core seed)
      (hc : AtOwner core seed a (.inl v)) (hw : AtOwner core seed a (.inr j)) : False := by
    have h := (CoreReturnRequest.auxiliaryRequestEquiv (matched core seed) (unmatched core seed) j).property
    change (requests core seed)[(auxiliaryRequest core seed j).val].second = none at h
    have he := congrArg (fun i : RequestIndex core seed => ((requests core seed)[i.val]'i.isLt).second) hw.2
    have hNone : (requests core seed)[a.1.val].second = none := he.symm.trans h
    change (requests core seed)[a.1.val].childAt a.2 = some v at hc
    rw [hw.1] at hc
    exact Option.some_ne_none v (hc.symm.trans hNone)
  rcases x with v | j <;> rcases y with w | k
  · exact congrArg Sum.inl (Option.some.inj (hx.symm.trans hy))
  · exact (hNo _ _ hx hy).elim
  · exact (hNo _ _ hy hx).elim
  · exact congrArg Sum.inr (auxiliaryRequest_injective core seed (hx.2.trans hy.2.symm))

theorem pathOwner_core_covers (v : {w : V // w ≠ g})
    (hv : v ∈ (requests core seed).flatMap CoreReturnRequest.coreChildren) :
    ∃ a : PathIndex core seed, pathOwner core seed a = .inl v := by
  obtain ⟨a, ha⟩ := CoreReturnRequest.childAt_covers (requests core seed) hv
  exact ⟨a, pathOwner_unique core seed a _ _ (pathOwner_has_role core seed a) ha⟩

theorem pathOwner_auxiliary (j : AuxIndex core seed) : pathOwner core seed (auxiliaryRequest core seed j, false) = .inr j :=
  pathOwner_unique core seed (auxiliaryRequest core seed j, false) _ _ (pathOwner_has_role core seed _) ⟨rfl, rfl⟩

theorem pathOwner_injective (hg : g ∈ hubs) : Function.Injective (pathOwner core seed) := by
  intro a b he
  have ha := pathOwner_has_role core seed a
  have hb := he.symm ▸ pathOwner_has_role core seed b
  cases h : pathOwner core seed a with
  | inl v =>
    rw [h] at ha hb
    exact CoreReturnRequest.childAt_injective (requests core seed)
      (List.nodup_append.mp (request_inventory core seed hg).1).1 a b ha hb
  | inr j =>
    rw [h] at ha hb
    exact Prod.ext (ha.2.symm.trans hb.2) (ha.1.trans hb.1.symm)

theorem pathOwner_child (hg : g ∈ hubs) (a : PathIndex core seed) (v : {w : V // w ≠ g})
    (hOwn : pathOwner core seed a = .inl v) :
    v ∈ ((requests core seed).flatMap CoreReturnRequest.coreChildren) ∧
      O.parent v ∉ core.providers ∧ O.parent v ≠ g := by
  have hRole := pathOwner_has_role core seed a
  rw [hOwn] at hRole
  have hIn : v ∈ ((requests core seed).flatMap CoreReturnRequest.coreChildren) :=
    List.mem_flatMap.mpr ⟨_, List.getElem_mem _, CoreReturnRequest.childAt_mem hRole⟩
  exact ⟨hIn, parent_fixed core seed hg hIn⟩

theorem preparedPath_coreEndpoints {M : ℕ} (layout : RequestLayout core seed M) {guard initial : ℤ}
    (paths : PreparedPaths core seed layout guard initial) (a : PathIndex core seed) (v : {w : V // w ≠ g})
    (hOwn : pathOwner core seed a = .inl v) : CoreEndpointSpec core seed layout v (paths.path a.1 a.2) := by
  have ha := pathOwner_has_role core seed a
  rw [hOwn] at ha
  rcases a with ⟨i, s⟩
  cases s
  · exact paths.secondCore i v ha
  · have hV : (requests core seed)[i.val].first = v := Option.some.inj ha
    exact hV ▸ paths.firstCore i

theorem preparedPath_auxiliaryEndpoints {M : ℕ} (layout : RequestLayout core seed M) {guard initial : ℤ}
    (paths : PreparedPaths core seed layout guard initial) (a : PathIndex core seed) (j : AuxIndex core seed)
    (hOwn : pathOwner core seed a = .inr j) :
    AuxiliaryEndpointSpec core seed layout guard initial j (paths.path a.1 a.2) := by
  have h := pathOwner_has_role core seed a
  rw [hOwn] at h
  rw [h.1, ← h.2]
  exact paths.auxiliary j

end HarmoniousTrees.Compact.ReservoirCoreSetup.RequestSeed
