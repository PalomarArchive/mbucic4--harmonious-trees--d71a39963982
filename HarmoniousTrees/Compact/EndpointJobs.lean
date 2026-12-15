module

public import HarmoniousTrees.Compact.SetupSchedule
public import HarmoniousTrees.Compact.SideSetup

@[expose] public section

/-! Register the endpoint assignments in the protected preparation
schedule. A bare or long interval needs independently fresh endpoints,
whereas a side triple needs the six joint affine labels. -/

namespace HarmoniousTrees.Compact

variable {V : Type*} [DecidableEq V] {parent : V → V} {root : V}

private theorem used_site_count (P : PartialRows parent root)
    {ambient : Finset V} (hAmbient : ∀ v ∈ P.used, v ∈ ambient) :
    (P.rows.map Prod.snd).toFinset.card ≤ ambient.card := by
  have h : (P.rows.map Prod.fst).toFinset ⊆ ambient := fun _ h => hAmbient _ (List.mem_toFinset.mp h)
  rw [List.toFinset_card_of_nodup P.values_nodup,List.length_map]
  simpa only [List.toFinset_card_of_nodup P.keys_nodup,List.length_map] using Finset.card_le_card h

namespace SetupJob

def independentEndpoints (keys : List V) (guard : Finset V) (hGuard : keys.toFinset ⊆ guard) :
    SetupJob parent root where
  keys := keys.toFinset
  guard := guard
  keys_guard := hGuard
  temporary := keys.toFinset
  predicate := fun P => ∀ v ∈ keys, v ∈ P.used ∧ 0 < P.value v
  stable := fun hKeep hPred v hv =>
    let h := hKeep v (hPred v hv).1
    ⟨h.1,h.2.symm ▸ (hPred v hv).2⟩

theorem independentEndpoints_installable
    (base : PartialRows parent root) (keys : List V) (guard : Finset V)
    (hGuard : keys.toFinset ⊆ guard) (hKeys : keys.Nodup) (ambient : Finset V)
    (reserve : Finset ℤ) (C : ℤ)
    (hC : ((ambient.card+reserve.card+keys.length : ℕ) : ℤ) ≤ C) :
    (independentEndpoints keys guard hGuard).Installable base ambient reserve C := by
  intro P _ hAmbient hFresh
  obtain ⟨Q,hKey,hRestore,hTemporary,hTransfer,hBound⟩ :=
    P.exists_fresh_temporary_rows keys hKeys (fun _ hv => hFresh _ (hGuard (List.mem_toFinset.mpr hv))) reserve
  have hCount := used_site_count P hAmbient
  refine ⟨Q,⟨congrArg List.toFinset hKey,hRestore,hTemporary,hTransfer,?_,?_⟩⟩
  · intro v hv
    have hu : v ∈ Q.apply.used := by
      rw [Q.used_append,hKey]
      exact List.mem_append_right _ hv
    have hs : v ∈ Q.newRows.map Prod.fst := hKey.symm ▸ hv
    obtain ⟨⟨u,y⟩,hr,rfl⟩ := List.mem_map.mp hs
    exact ⟨hu,(Q.value_added _ _ hr).symm ▸ (hBound _ (List.mem_map_of_mem hr)).2.1⟩
  · intro a ha
    obtain ⟨hF,hPos,hA⟩ := hBound a ha
    refine ⟨hF,?_⟩
    rw [abs_of_pos hPos]
    apply (hA.trans ?_).trans hC
    exact_mod_cast (show (P.rows.map Prod.snd).toFinset.card+reserve.card+keys.length ≤
      ambient.card+reserve.card+keys.length by omega)

end SetupJob

namespace SidePaths.Place

variable {c : ℕ} (place : Place parent c)

def endpointJob (guard : Finset V) (hGuard : place.endpointsKeys.toFinset ⊆ guard) :
    SetupJob parent root where
  keys := place.endpointsKeys.toFinset
  guard := guard
  keys_guard := hGuard
  temporary := place.endpointsKeys.toFinset
  predicate := fun P => ∃ a b : ℤ,
    (∀ i, place.upper i ∈ P.used ∧ P.value (place.upper i) = p a b i ∧ p a b i ≠ 0) ∧
    (∀ i, place.lower i ∈ P.used ∧ P.value (place.lower i) = q c a b i ∧ q c a b i ≠ 0) ∧
    (∀ i j, 0 < j → j ≤ c → y c a b 0 (i+1) j ≠ y c a b 0 i j)
  stable := by
    rintro P R hKeep ⟨a,b,hUp,hLow,hOffsets⟩
    refine ⟨a,b,fun i => ?_,fun i => ?_,hOffsets⟩
    · have h := hKeep _ (hUp i).1
      exact ⟨h.1,h.2.trans (hUp i).2.1,(hUp i).2.2⟩
    · have h := hKeep _ (hLow i).1
      exact ⟨h.1,h.2.trans (hLow i).2.1,(hLow i).2.2⟩

theorem endpointJob_installable (base : PartialRows parent root)
    (guard : Finset V) (hGuard : place.endpointsKeys.toFinset ⊆ guard)
    (hc : 0 < c) (hKeys : place.endpointsKeys.Nodup) (ambient : Finset V)
    (reserve : Finset ℤ) (C : ℤ)
    (hC : ((6+2*c : ℕ) : ℤ)*((37+6*(ambient.card+reserve.card)+3*c : ℕ) : ℤ) ≤ C) :
    (place.endpointJob guard hGuard).Installable base ambient reserve C := by
  intro P _ hAmbient hFresh
  obtain ⟨a,b,Q,hKey,hTemp,hRest,hTransfer,hUp,hLow,hOffsets,hBound⟩ :=
    place.assign_endpoints P hc reserve hKeys (fun _ hv => hFresh _ (hGuard (List.mem_toFinset.mpr hv)))
  have hSite (v : V) (hv : v ∈ place.endpointsKeys) : v ∈ Q.apply.used := by
    rw [Q.used_append,hKey]
    exact List.mem_append_right _ hv
  have hCount := (Finset.card_union_le (P.rows.map Prod.snd).toFinset reserve).trans
    (Nat.add_le_add_right (used_site_count P hAmbient) _)
  refine ⟨Q,⟨congrArg List.toFinset hKey,hRest,hTemp,hTransfer,?_,?_⟩⟩
  · refine ⟨a,b,fun i => ⟨hSite _ ?_,hUp i⟩,fun i => ⟨hSite _ ?_,hLow i⟩,hOffsets⟩
    · exact List.mem_append_left _ (List.mem_ofFn.mpr ⟨i,rfl⟩)
    · exact List.mem_append_right _ (List.mem_ofFn.mpr ⟨i,rfl⟩)
  · intro d hd
    refine ⟨(hBound d hd).1,((hBound d hd).2.trans ?_).trans hC⟩
    apply mul_le_mul_of_nonneg_left _ (by positivity)
    exact_mod_cast (show 37+6*((P.rows.map Prod.snd).toFinset ∪ reserve).card+3*c ≤
      37+6*(ambient.card+reserve.card)+3*c by omega)

end SidePaths.Place
end HarmoniousTrees.Compact
