module

public import HarmoniousTrees.Compact.ReservoirCompletion

@[expose] public section

/-! Complete the reservoir's integer labelling and retain its explicit
span and the unchanged prescribed hub labels. -/

namespace HarmoniousTrees.Compact.PreparedReservoirModel

open GroupedRankPairs ReservoirCoreSetup ReservoirCoreSetup.RequestSeed ProviderLayout
open scoped BigOperators

variable {V U : Type*} [Fintype V] [DecidableEq V] [DecidableEq U] {G : SimpleGraph V} {T : SimpleGraph U}
  [Finite U] [Fintype G.edgeSet] [DecidableRel G.Adj] {g : V}
variable {O : RootedOrientation G g} {hTree : G.IsTree}
variable {hubs candidates : Finset V} {hubLabel : V → ℤ} {Q I B M : ℕ} {guard : ℤ}
variable {available : V → Finset U}
variable (model : PreparedReservoirModel O hTree hubs candidates hubLabel available I B Q M guard)

noncomputable def reservoirLowerBound (K hubCap : ℕ) : ℝ :=
  let C := max (ordinaryMagnitudeBound hubs.card 0) (13 * K * B)
  (-((70 : ℝ) * Q + (((3 + model.core.partition.exceptions.card : ℕ) : ℝ) * (C : ℝ) *
    ∑ r ∈ Finset.Ico 1 (I + 1), (rankedCoreWeights O available model.rank r : ℝ)) +
      (hubCap : ℝ) * Fintype.card V + (Q : ℝ) * (3 * (B : ℝ)) + 2 * (guard : ℝ) * Fintype.card V))

theorem exists_reservoir_integer_labelling (iso : G ≃g T.induce (skeletonVertices T)) (hT : T.Connected)
    (hg : g ∈ hubs) (hQ : 0 < Q) (hB : 100 ≤ B) (hM : 0 < M) (hMQ : M ≤ Q) (hGuard : 0 < guard)
    (h₁ : hubs.card ≤ I) (h₂ : 3 * B + 70 ≤ I) (hMass : 0 < I / B)
    (hSize : 2 * (16 * B + 24) * 27 * I ≤ Q) {K : ℕ} (hScale : Q = K * I)
    (ambientAvailable : U → Finset U) (hAmbient : ∀ v, ambientAvailable (iso v).val = available v)
    (hGraphLeaves : ∀ u w, w ∈ ambientAvailable u → IsLeafAt T w u)
    (hAvailable : ∀ v w, w ∈ available v ↔ IsLeafAt T w (iso v).val)
    (hOutside : ∀ v w, w ∈ available v → w ∉ skeletonVertices T)
    (owner : U → V) (hOwner : ∀ v w, w ∈ available v → owner w = v)
    (guardParent : V) (hGuardHub : guardParent ∈ hubs)
    (hGuardLabel : ∀ _ : Fin (guardDemands model), hubLabel guardParent = guard)
    (hubCap : ℕ) (hHubCap : ∀ v ∈ hubs, hubLabel v ≤ hubCap)
    (hLeaves : ∀ v ∈ candidates, 4 * B ≤ (available v).card) (hGuards : guardDemands model ≤ (available guardParent).card) :
    ∃ chosen : Demand model ↪ U,
      (∀ i : Fin (guardDemands model), chosen (.inl (.inr (.inr i))) ∈ available guardParent) ∧
      (∀ w, (w ∈ Set.range chosen ∧ owner w ∈ hubs) ↔
        ∃ i : Fin (guardDemands model), chosen (.inl (.inr (.inr i))) = w) ∧
      let excluded := unusedHubLeaves (hubs := hubs) (available := available) chosen
      let hi := max (45 * (Q : ℤ)) (1 + 2 * Nat.card (excludedᶜ : Set U) + 13 * (Q : ℤ))
      ∃ least : ℤ, reservoirLowerBound model K hubCap ≤ (least : ℝ) ∧ ∃ label : (excludedᶜ : Set U) → ℤ,
        Function.Injective label ∧ HasDistinctEdgeSums (T.induce excludedᶜ) label ∧
        (∀ v ∈ hubs, ∃ hv : (iso v).val ∉ excluded, label ⟨(iso v).val, hv⟩ = hubLabel v) ∧
        (∀ v, label v ∈ Set.Icc least hi) ∧
        Set.range (fun e : (T.induce excludedᶜ).edgeSet => edgeSum label e.val) = Set.range label \ {least} := by
  classical
  obtain ⟨values, chosen, hValues, hDirect, hReserve, hSelected, hRemaining, old, hInj, hSums, hKeep, hOld, hLeast, hColour⟩ :=
    exists_preliminary_reservoir_labelling model iso hg hQ hB hM hMQ hGuard h₁ h₂ hMass hSize hScale
      ambientAvailable hAmbient hGraphLeaves hOutside owner hOwner guardParent hGuardHub hGuardLabel hLeaves hGuards
  have hChosen d := (hSelected d).1
  have hDirectAway (d : directLeavesSet model.core model.seed) : owner d.val ∉ hubs := by
    obtain ⟨m, hm, hd⟩ := List.mem_flatMap.mp (List.mem_toFinset.mp d.property)
    have hAway := matched_owner_away_from_high_hubs model.core model.seed owner hOwner m hm
    intro hh
    cases m with
    | coreCore _ _ => simp [MatchedChildren.directLeaves] at hd
    | leafLeaf _ _ => simp [MatchedChildren.directLeaves] at hd
    | coreLeaf a w =>
      have he : d.val = w := by simpa [MatchedChildren.directLeaves] using hd
      rw [he] at hh
      exact hAway.2 (Finset.mem_insert_of_mem hh)
    | leafCore w a =>
      have he : d.val = w := by simpa [MatchedChildren.directLeaves] using hd
      rw [he] at hh
      exact hAway.1 (Finset.mem_insert_of_mem hh)
  have hGuardUsed := selected_hub_leaves_are_guards model.core model.seed model.layout
    (extendedProviders model.core model.seed) guardParent hGuardHub owner hOwner hDirectAway chosen hDirect hChosen
  obtain ⟨hPositiveSum, label, hLabelInj, hLabelSums, hLabelKeep, hBounds, hBalance⟩ := finish_preliminary_reservoir_labelling
    model iso hT hg hQ (by omega) hM hMQ hGuard hMass hScale values hValues hAvailable hOutside owner hOwner guardParent hGuardHub
    chosen hDirect hReserve hChosen hRemaining old hInj hSums hKeep hOld hLeast hColour
  have hLower := reservoir_terminal_lower_budget model.core model.seed model.layout owner hOwner model.antitone values hg hQ hB hM hMQ
    hValues hScale hubCap hHubCap hGuard.le _ hPositiveSum
  refine ⟨chosen, fun i => (hSelected (.inl (.inr (.inr i)))).1,
    hGuardUsed, _, hLower, label, hLabelInj, hLabelSums, ?_, hBounds, hBalance⟩
  intro v hv
  obtain ⟨hv', hEq⟩ := hLabelKeep ⟨(iso v).val, Or.inl (iso v).property⟩
  have hFixed : integerLabel model.core model.layout values v = hubLabel v := by
    rw [integerLabel, dite_eq_right (fun h => Finset.disjoint_left.mp model.core.hubsDisjoint hv h), model.core.hubValues _ hv]
  exact ⟨hv', hEq.trans ((hKeep v).trans hFixed)⟩

end HarmoniousTrees.Compact.PreparedReservoirModel
