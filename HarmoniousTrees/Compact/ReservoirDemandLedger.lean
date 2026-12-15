module

public import HarmoniousTrees.Compact.ReservoirCorrectionDemands
public import HarmoniousTrees.Compact.ReservoirLeafInventory

@[expose] public section

/-! Enumerate every actual reservoir leaf demand, and verify its parent
label against the combined shifts of the route network. -/

namespace HarmoniousTrees.Compact.ReservoirCoreSetup.RequestSeed

open GroupedRankPairs ProviderLayout

variable {V U : Type*} [Fintype V] [DecidableEq V] [DecidableEq U] {G : SimpleGraph V}
  [Fintype G.edgeSet] [DecidableRel G.Adj] {g : V}
variable {O : RootedOrientation G g} {hTree : G.IsTree}
variable {hubs candidates : Finset V} {hubLabel : V → ℤ} {Q I B : ℕ}
variable {rank : {v : V // v ∉ hubs} ≃ Rank I}
variable (core : ReservoirCoreSetup O hTree hubs candidates hubLabel (Q : ℤ) I B rank)
variable {available : V → Finset U} (seed : core.RequestSeed available)
variable {M : ℕ} (layout : RequestLayout core seed M)

def joinKeys {A C : Type*} (xs : List A) (ys : List C) : List (A ⊕ C) :=
  xs.map Sum.inl ++ ys.map Sum.inr

private theorem joinKeys_exact {A C : Type*} {xs : List A} {ys : List C}
    (hx : xs.Nodup ∧ ∀ a, a ∈ xs) (hy : ys.Nodup ∧ ∀ c, c ∈ ys) :
    (joinKeys xs ys).Nodup ∧ ∀ d, d ∈ joinKeys xs ys := by
  refine ⟨List.nodup_append.mpr ⟨hx.1.map Sum.inl_injective, hy.1.map Sum.inr_injective, ?_⟩, ?_⟩
  · intro a ha b hb he
    obtain ⟨a, _, rfl⟩ := List.mem_map.mp ha
    obtain ⟨b, _, rfl⟩ := List.mem_map.mp hb
    cases he
  · rintro (a | c)
    · exact List.mem_append_left _ (List.mem_map_of_mem (hx.2 a))
    · exact List.mem_append_right _ (List.mem_map_of_mem (hy.2 c))

noncomputable def reservoirDemandKeys (nGuards : ℕ) :
    List (RouteDemands core seed (extendedProviders core seed) (routedExceptional core seed).card nGuards) :=
  joinKeys (joinKeys
    (joinKeys ((allocatedRequests core seed).flatMap ProviderAllocation.requestLeafDemands) (correctionKeys core seed))
    (joinKeys (List.finRange (70 + (routedExceptional core seed).card)) (List.finRange nGuards)))
    (Finset.univ : Finset (directLeavesSet core seed)).toList

theorem reservoirDemandKeys_exact (nGuards : ℕ) :
    (reservoirDemandKeys core seed nGuards).Nodup ∧ ∀ d, d ∈ reservoirDemandKeys core seed nGuards := by
  have ha := allocatedRequests_exact core seed
  exact joinKeys_exact (joinKeys_exact
    (joinKeys_exact (ProviderAllocation.all_requestLeafDemands _ ha.1 ha.2) (correctionKeys_exact core seed))
    (joinKeys_exact ⟨List.nodup_finRange _, List.mem_finRange⟩ ⟨List.nodup_finRange _, List.mem_finRange⟩))
    ⟨Finset.nodup_toList _, fun d => Finset.mem_toList.mpr (Finset.mem_univ d)⟩

theorem reservoirDemandKeys_values [Nonempty (Batch core layout)] (hg : g ∈ hubs)
    (owner : U → V) (hOwner : ∀ v w, w ∈ available v → owner w = v) (guardParent : V)
    (values : Batch core layout → ℤ) (guard : ℤ) (nGuards : ℕ)
    (hGuardLabel : ∀ _ : Fin nGuards, integerLabel core layout values guardParent = guard) :
    let label := integerLabel core layout values
    let parent := routeDemandParent core seed layout (extendedProviders core seed) guardParent owner
      (nSpecial := (routedExceptional core seed).card) (nGuards := nGuards)
    let digit := ((allocatedRequests core seed).flatMap ProviderAllocation.requestLeafDemands).map
      (fun d => label (layout.allocation.batchLeafParent (vertexSlots core layout) d).val)
    let extra := (routedChildren core seed).attach.toList.flatMap (fun v => childCorrections core label v.val)
    let qShifts := List.replicate 70 (Q : ℤ)
    let guardShifts := List.replicate nGuards guard
    let direct := ((matched core seed).flatMap MatchedChildren.directLeaves).map (label ∘ owner)
    ((reservoirDemandKeys core seed nGuards).map (label ∘ parent)).Perm (digit ++ extra ++ qShifts ++ guardShifts ++ direct) := by
  classical
  intro label parent digit extra qShifts guardShifts direct
  let extParent := ProviderOpposite.extensionParent (vertexSlots core layout) (extendedProviders core seed)
  let extShifts := (correctionKeys core seed).map (fun d => label (extParent d).val)
  have hHigh : label core.high = (Q : ℤ) := by simp [label, integerLabel, core.highNotProvider, core.highValue]
  have hFixed : (List.finRange (70 + (routedExceptional core seed).card)).map (fun _ => label core.high) =
      qShifts ++ List.replicate (routedExceptional core seed).card (Q : ℤ) := by
    rw [hHigh, ← List.replicate_add]
    have mapConst (l : List (Fin (70 + (routedExceptional core seed).card))) :
        l.map (fun _ => (Q : ℤ)) = List.replicate l.length (Q : ℤ) := by
      induction l with
      | nil => rfl
      | cons v l ih => simp [ih, List.replicate_succ]
    rw [mapConst, List.length_finRange]
  have hGuard : (List.finRange nGuards).map (fun _ => label guardParent) = guardShifts := by
    calc
      _ = (List.finRange nGuards).map (fun _ => guard) := List.map_congr_left (fun i _ => hGuardLabel i)
      _ = _ := by
        have mapConst (l : List (Fin nGuards)) : l.map (fun _ => guard) = List.replicate l.length guard := by
          induction l with
          | nil => rfl
          | cons v l ih => simp [ih, List.replicate_succ]
        rw [mapConst, List.length_finRange]
  have hDirect : (((Finset.univ : Finset (directLeavesSet core seed)).toList).map (label ∘ owner ∘ Subtype.val)).Perm direct := by
    have hp : ((Finset.univ : Finset (directLeavesSet core seed)).toList.map Subtype.val).Perm
        ((matched core seed).flatMap MatchedChildren.directLeaves) := by
      refine (List.perm_ext_iff_of_nodup ((Finset.nodup_toList _).map Subtype.val_injective)
        (List.nodup_append.mp (matched_leaf_lists_nodup core seed owner hOwner)).1).mpr ?_
      intro d
      simp only [Finset.mem_toList, List.mem_map, Finset.mem_univ, true_and]
      exact ⟨fun ⟨v, hv⟩ => hv ▸ List.mem_toFinset.mp v.property,
        fun hd => ⟨⟨d, List.mem_toFinset.mpr hd⟩, rfl⟩⟩
    simpa only [direct, List.map_map, Function.comp_assoc] using hp.map (label ∘ owner)
  have hExtra : extra.Perm (extShifts ++ List.replicate (routedExceptional core seed).card (Q : ℤ)) :=
    reservoir_correction_shift_inventory core seed layout hg values
  have hValues : ((reservoirDemandKeys core seed nGuards).map (label ∘ parent)) =
      (digit ++ extShifts) ++ (qShifts ++ List.replicate (routedExceptional core seed).card (Q : ℤ) ++ guardShifts) ++
        ((Finset.univ : Finset (directLeavesSet core seed)).toList.map (label ∘ owner ∘ Subtype.val)) := by
    simp only [reservoirDemandKeys, joinKeys, List.map_append, List.map_map]
    change (digit ++ extShifts) ++ ((List.finRange _).map (fun _ => label core.high) ++
      (List.finRange _).map (fun _ => label guardParent)) ++ _ = _
    rw [hFixed, hGuard]
    rfl
  rw [hValues]
  refine ((List.Perm.refl _).append hDirect).trans ?_
  have hSwap : ((digit ++ extShifts) ++ (qShifts ++ List.replicate (routedExceptional core seed).card (Q : ℤ) ++ guardShifts) ++ direct).Perm
      ((digit ++ (extShifts ++ List.replicate (routedExceptional core seed).card (Q : ℤ))) ++ qShifts ++ guardShifts ++ direct) := by
    apply Multiset.coe_eq_coe.mp
    simp only [← Multiset.coe_add]
    ac_rfl
  exact hSwap.trans ((((hExtra.symm.append_left digit).append_right qShifts).append_right guardShifts).append_right direct)

end HarmoniousTrees.Compact.ReservoirCoreSetup.RequestSeed
