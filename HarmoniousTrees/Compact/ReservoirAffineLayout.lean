module

public import HarmoniousTrees.Compact.ReservoirEndpointTable
public import HarmoniousTrees.Compact.LayoutSites
public import HarmoniousTrees.Compact.LayoutBudget

@[expose] public section

/-! Establish the syntactic hypotheses of the affine test for the actual
reservoir return paths. -/

namespace HarmoniousTrees.Compact.ReservoirCoreSetup.RequestSeed

open GroupedRankPairs ProviderLayout

variable {V Leaf : Type*} [Fintype V] [DecidableEq V] {G : SimpleGraph V}
  [Fintype G.edgeSet] [DecidableRel G.Adj] {g : V}
variable {O : RootedOrientation G g} {hTree : G.IsTree}
variable {hubs candidates : Finset V} {hubLabel : V → ℤ} {Q I B : ℕ}
variable {rank : {v : V // v ∉ hubs} ≃ Rank I}
variable (core : ReservoirCoreSetup O hTree hubs candidates hubLabel (Q : ℤ) I B rank)
variable {available : V → Finset Leaf} (seed : core.RequestSeed available)

theorem auxiliary_path_constant_data {M : ℕ} (layout : RequestLayout core seed M) {guard : ℤ}
    (paths : PreparedPaths core seed layout guard (-50 * Q)) (a : PathIndex core seed)
    (j : AuxIndex core seed) (hOwn : pathOwner core seed a = .inr j) :
    (paths.path a.1 a.2).start.constant = auxEndpoint core seed guard j false ∧
    (paths.path a.1 a.2).finish.constant = auxEndpoint core seed guard j true := by
  have h := preparedPath_auxiliaryEndpoints core seed layout paths a j hOwn (fun _ => 0)
  simpa [AffineForm.eval, auxEndpoint, blockAt] using h

theorem prepared_paths_forms_injective {M : ℕ} (layout : RequestLayout core seed M) [Nonempty (Batch core layout)]
    (hg : g ∈ hubs) (hQ : 0 < Q) (hM : 0 < M) (hMQ : M ≤ Q) {guard : ℤ} (hGuard : 0 < guard)
    (hShifts : ∀ d ∈ unmatchedShifts core seed, AllowedShift guard d)
    (paths : PreparedPaths core seed layout guard (-50 * Q)) :
    Function.Injective (layoutForm (actualEarlier core seed layout guard) (fun a : PathIndex core seed => paths.path a.1 a.2)) := by
  classical
  let old := actualEarlier core seed layout guard
  let path (a : PathIndex core seed) := paths.path a.1 a.2
  have hQi : 0 < (Q : ℤ) := by exact_mod_cast hQ
  have hOld := actualEarlier_valid_injective core seed layout hg hQ hGuard hShifts
  have hDigits := layout.allocation.batchDigit_bounds (m := 12 * (I / B)) hM hMQ
    (fun i _ => actualRequestShift_le core seed hg hQ i)
  obtain ⟨start, hStart⟩ := exists_actual_endpoints core seed layout hg hGuard hShifts paths false
  obtain ⟨finish, hFinish⟩ := exists_actual_endpoints core seed layout hg hGuard hShifts paths true
  have hStartInj : Function.Injective (fun a => (path a).start) :=
    keyed_layout_forms_injective hQi (fun b => (hDigits b).1) old hOld.1 hOld.2 _ start hStart
  have hFinishInj : Function.Injective (fun a => (path a).finish) :=
    keyed_layout_forms_injective hQi (fun b => (hDigits b).1) old hOld.1 hOld.2 _ finish hFinish
  have hConst (a : PathIndex core seed) (v : {w : V // w ≠ g}) (hv : pathOwner core seed a = .inl v)
      (hc : (path a).start.coeff = 0) :
      v.val ∉ core.providers ∧ (path a).start.constant = core.fixed.label v.val -
        (if v.val ∈ core.exceptionalVertices then (Q : ℤ) else 0) ∧
      (path a).finish.constant = core.fixed.label v.val + core.fixed.label (O.parent v) := by
    simpa only [decide_eq_true_eq] using constant_actual_core_endpoints core layout v (decide (v.val ∈ core.exceptionalVertices))
      (pathOwner_child core seed hg a v hv).2.1 (path a) (preparedPath_coreEndpoints core seed layout paths a v hv) hc
  have hSizes (a : PathIndex core seed) (hc : (path a).start.coeff = 0) :
      (|(path a).start.constant| ≤ 2 * (Q : ℤ) ∨ (path a).start.constant ≤ -40 * (Q : ℤ)) ∧
      (|(path a).finish.constant| ≤ 2 * (Q : ℤ) ∨ (path a).finish.constant ≤ -40 * (Q : ℤ)) := by
    cases h : pathOwner core seed a with
    | inl v =>
      obtain ⟨hv, hs, hf⟩ := hConst a v h hc
      have hx := abs_le.mp (fixedLabel_abs_le core v.val hv)
      have hp := abs_le.mp (fixedLabel_abs_le core (O.parent v) (pathOwner_child core seed hg a v h).2.1)
      rw [hs, hf]
      refine ⟨Or.inl (abs_le.mpr ?_), Or.inl (abs_le.mpr (by omega))⟩
      split <;> omega
    | inr j =>
      obtain ⟨hs, hf⟩ := auxiliary_path_constant_data core seed layout paths a j h
      have hx := ((auxiliaryEndpoint_inventory core seed hGuard hShifts false).2 j).2.2
      have hy := ((auxiliaryEndpoint_inventory core seed hGuard hShifts true).2 j).2.2
      refine ⟨Or.inr ?_, Or.inr ?_⟩
      · change (paths.path a.1 a.2).start.constant ≤ _; rw [hs]; omega
      · change (paths.path a.1 a.2).finish.constant ≤ _; rw [hf]; omega
  have hUnitCore (k : ActualOldKey core seed guard) {b : Batch core layout} {s n : ℤ} {t : Bool}
      (hk : old k = .provider b s t n) (hs : s = 1 ∨ s = -1) :
      ∃ k' : CoreSites G g, k = .inl k' :=
    core.unit_slope_graphEarlier_from_core _ _ _ (placement core layout)
      (fun _ hv => ProviderTags.fromSlots_sign_unit _ hv) (fun _ hv => (Finset.mem_filter.mp hv).2) k hk hs
  have hProtect (a : PathIndex core seed) (k : ActualOldKey core seed guard) (b : Batch core layout)
      (s : ℤ) (t : Bool) (n : ℤ) (hk : old k = .provider b s t n) (hs : s = 1 ∨ s = -1)
      (hc : (path a).start.coeff = 0) :
      (b = (path a).first → (path a).start.constant ≠ n) ∧ (b = (path a).second → (path a).finish.constant ≠ n) := by
    have hn : |10 * n| ≤ (Q : ℤ) := by
      have ht := hOld.2 k
      change (old k).valid Q at ht
      rw [hk] at ht
      exact ht.2
    cases h : pathOwner core seed a with
    | inr j =>
      obtain ⟨hx, hy⟩ := auxiliary_path_constant_data core seed layout paths a j h
      have hx' := ((auxiliaryEndpoint_inventory core seed hGuard hShifts false).2 j).2.2
      have hy' := ((auxiliaryEndpoint_inventory core seed hGuard hShifts true).2 j).2.2
      change (b = (path a).first → (paths.path a.1 a.2).start.constant ≠ n) ∧
        (b = (path a).second → (paths.path a.1 a.2).finish.constant ≠ n)
      rw [hx, hy]
      exact ⟨fun _ => walk_endpoint_avoids_neighbour hQi (by omega) hn,
        fun _ => walk_endpoint_avoids_neighbour hQi (by omega) hn⟩
    | inl v =>
      obtain ⟨hv, hx, hy⟩ := hConst a v h hc
      obtain ⟨k', rfl⟩ := hUnitCore k hk hs
      obtain ⟨_, hP, hAway⟩ := pathOwner_child core seed hg a v h
      have hCore : coreEarlierSite core.providers (placement core layout) core.fixed.label k'.val = .provider b s t n := hk
      rw [hx, hy]
      refine ⟨?_, fun _ => core_earlier_colour_protection core hg _ v hv hP hAway k' hCore⟩
      intro hb
      by_cases he : v.val ∈ core.exceptionalVertices
      · simp only [he, ite_true]
        have hNotHigh : v.val ≠ core.high := fun hh => Finset.disjoint_left.mp (core.exceptional_not_marked hg)
          he (Finset.mem_insert.mpr (Or.inl hh))
        exact exceptional_start_avoids_neighbour hQi (core.fixedSmall _ hv hNotHigh) hn
      · simp only [he, ite_false, sub_zero]
        apply core_earlier_child_protection core hg (placement core layout) v hv k' hCore
        intro w hw hAdj
        have hRole := pathOwner_has_role core seed a
        rw [h] at hRole
        have hStart := (requests core seed)[a.1.val].startVertices_mem Subtype.val core.exceptionalVertices
          (CoreReturnRequest.childAt_mem hRole) he
        rw [hb]
        change (placement core layout).batch w ≠ (paths.path a.1 a.2).first
        rw [paths.firstBatch]
        simpa [placement, ProviderTags.fromSlots, hw] using
          vertexSlots_excludes_start core layout ⟨a.1, Finset.mem_univ _⟩ true hStart ⟨w, hw⟩ (Or.inr hAdj)
  exact layoutForm_injective hQi hDigits old path hOld.1 hOld.2 hStartInj hFinishInj
    (fun r hc => (hSizes r hc).1) (fun r hc => (hSizes r hc).2)
    (fun r k b s t n hk hs hb hc => (hProtect r k b s t n hk hs hc).1 hb)
    (fun r k b s t n hk hs hb hc => (hProtect r k b s t n hk hs hc).2 hb)

end HarmoniousTrees.Compact.ReservoirCoreSetup.RequestSeed
