module

public import HarmoniousTrees.Compact.ReservoirPreliminary
public import HarmoniousTrees.Compact.ReservoirResidualGraph
public import HarmoniousTrees.Compact.ReservoirTerminalShifts

@[expose] public section

/-! Complete the integer labelling after the reservoir routes are placed,
leaving precisely the unused direct hub leaves outside the graph. -/

namespace HarmoniousTrees.Compact.PreparedReservoirModel

open GroupedRankPairs ReservoirCoreSetup ReservoirCoreSetup.RequestSeed ProviderLayout

variable {V U : Type*} [Fintype V] [DecidableEq V] [DecidableEq U] {G : SimpleGraph V} {T : SimpleGraph U}
  [Finite U] [Fintype G.edgeSet] [DecidableRel G.Adj] {g : V}
variable {O : RootedOrientation G g} {hTree : G.IsTree}
variable {hubs candidates : Finset V} {hubLabel : V → ℤ} {Q I B M : ℕ} {guard : ℤ}
variable {available : V → Finset U}
variable (model : PreparedReservoirModel O hTree hubs candidates hubLabel available I B Q M guard)

theorem finish_preliminary_reservoir_labelling (iso : G ≃g T.induce (skeletonVertices T)) (hT : T.Connected)
    (hg : g ∈ hubs) (hQ : 0 < Q) (hB : 0 < B) (hM : 0 < M) (hMQ : M ≤ Q) (hGuard : 0 < guard) (hMass : 0 < I / B)
    {K : ℕ} (hScale : Q = K * I) (values : Batch model.core model.layout → ℤ)
    (hValues : ∀ b, values b ∈ Set.Icc (8 * (Q : ℤ)) (9 * (Q : ℤ)))
    (hAvailable : ∀ v w, w ∈ available v ↔ IsLeafAt T w (iso v).val)
    (hOutside : ∀ v w, w ∈ available v → w ∉ skeletonVertices T)
    (owner : U → V) (hOwner : ∀ v w, w ∈ available v → owner w = v)
    (guardParent : V) (hGuardHub : guardParent ∈ hubs) (chosen : Demand model ↪ U)
    (hDirect : ∀ d : directLeavesSet model.core model.seed, chosen (.inr d) = d.val)
    (hReserve : ∀ d : ProviderDemands model.core model.seed (extendedProviders model.core model.seed),
      chosen (.inl (.inl d)) ∈ reservedAt model.core (available := available)
        (providerDemandParent model.core model.seed model.layout (extendedProviders model.core model.seed) d).val)
    (hChosen : ∀ d, chosen d ∈ available (routeDemandParent model.core model.seed model.layout
      (extendedProviders model.core model.seed) guardParent owner d))
    (hSame : ∀ v : model.core.providers,
      (reservedAt model.core (available := available) v.val \ Finset.univ.map chosen).card =
        (reservedAt model.core (available := available)
          (ProviderOpposite.opposite (vertexSlots model.core model.layout) v).val \ Finset.univ.map chosen).card)
    (old : (skeletonVertices T ∪ Set.range chosen : Set U) → ℤ) (hInj : Function.Injective old)
    (hSums : HasDistinctEdgeSums (T.induce (skeletonVertices T ∪ Set.range chosen)) old)
    (hKeep : ∀ v : V, old ⟨(iso v).val, Or.inl (iso v).property⟩ = integerLabel model.core model.layout values v)
    (hOld : ∀ v, old v ∈ Set.Icc (reservoirWalkLeast Q guard (unmatchedShifts model.core model.seed)) (45 * (Q : ℤ)))
    (hLeast : reservoirWalkLeast Q guard (unmatchedShifts model.core model.seed) ∈ Set.range old)
    (hColour : Set.range (fun e : (T.induce (skeletonVertices T ∪ Set.range chosen)).edgeSet => edgeSum old e.val) =
      Set.range old \ {reservoirWalkLeast Q guard (unmatchedShifts model.core model.seed)}) :
    let excluded := unusedHubLeaves (hubs := hubs) (available := available) chosen
    let picked := (Finset.univ : Finset (Demand model)).map chosen
    let positive := (remainingUnmatchedLeaves model.core model.seed picked).map (integerLabel model.core model.layout values ∘ owner)
    let allPositive := ((unmatchedNonhubChildren model.core model.seed).filterMap MatchedChildren.leafVertex).map
      (integerLabel model.core model.layout values ∘ owner)
    let leftover := (nonhubLeaves model.core (available := available)).filter (fun w => decide (w ∉ picked))
    let lo := reservoirWalkLeast Q guard (unmatchedShifts model.core model.seed) - positive.sum
    let hi := max (45 * (Q : ℤ)) (1 + 2 * Nat.card (excludedᶜ : Set U) + 13 * (Q : ℤ))
    positive.sum ≤ allPositive.sum ∧ ∃ label : (excludedᶜ : Set U) → ℤ,
      Function.Injective label ∧ HasDistinctEdgeSums (T.induce excludedᶜ) label ∧
      (∀ w : (skeletonVertices T ∪ Set.range chosen : Set U), ∃ hw : w.val ∉ excluded, label ⟨w.val, hw⟩ = old w) ∧
      (∀ v, label v ∈ Set.Icc lo hi) ∧
      Set.range (fun e : (T.induce excludedᶜ).edgeSet => edgeSum label e.val) = Set.range label \ {lo} := by
  classical
  intro excluded picked positive allPositive leftover lo hi
  let c := model.core
  let seed := model.seed
  let layout := model.layout
  let W := reservoirWalkLeast Q guard (unmatchedShifts c seed)
  let lab := integerLabel c layout values
  let used : Set U := skeletonVertices T ∪ Set.range chosen
  letI : Nonempty (Batch c layout) := batch_nonempty c layout hMass
  have hUsedMem := residual_graph_leaf_membership c iso hT chosen owner hOwner hAvailable hOutside
  have hUsed : used ⊆ excludedᶜ := hUsedMem.1
  obtain ⟨keys, hKeys, hCover, hKeysVal⟩ := residual_graph_leaf_keys c iso hT chosen owner hOwner hAvailable hOutside
  let parent (w : residualLeaves excluded used) : ((residualLeaves excluded used)ᶜ : Set (excludedᶜ : Set U)) :=
    let p := iso (owner w.val.val)
    ⟨⟨p.val, hUsed (Or.inl p.property)⟩, not_not.mpr (Or.inl p.property)⟩
  have hAt (w : residualLeaves excluded used) : w.val.val ∈ available (owner w.val.val) := by
    have hw : w.val.val ∈ leftover := (hUsedMem.2 _).mpr ⟨w.val.property, w.property⟩
    obtain ⟨v, _, hv⟩ := (nonhubLeaves_mem c w.val.val).mp (List.mem_filter.mp hw).1
    exact (hOwner _ _ hv).symm ▸ hv
  have hParent (w : residualLeaves excluded used) : IsLeafAt (T.induce excludedᶜ) w.val (parent w).val := by
    have h := (hAvailable _ _).mp (hAt w)
    exact ⟨h.1, fun u hu => Subtype.ext (h.2 u.val hu)⟩
  have hLabel : Function.Injective lab := by
    intro a b he
    have h := hInj ((hKeep a).trans (he.trans (hKeep b).symm))
    exact iso.injective (Subtype.ext (congrArg (fun w : used => w.val) h))
  have hZero : lab g = 0 := by
    have hn : g ∉ c.providers := fun h => Finset.disjoint_left.mp c.hubsDisjoint hg h
    simp [lab, integerLabel, hn, c.fixed.zero]
  obtain ⟨hPos, hPosSum, pairs, hPairs, hPerm⟩ := terminal_nonhub_shift_inventory c seed layout (extendedProviders c seed)
    guardParent hGuardHub owner hOwner chosen hDirect hReserve hChosen hSame model.antitone values hLabel hZero hg hQ hB hM hMQ hValues hScale
  have hShift : (keys.map (old ∘ residualComplementIso T hUsed ∘ parent)).Perm
      (positive ++ (pairs.map (fun a => [a, -a])).flatten) := by
    have he (w : residualLeaves excluded used) : (old ∘ residualComplementIso T hUsed ∘ parent) w = lab (owner w.val.val) := by
      exact hKeep (owner w.val.val)
    have he' : keys.map (old ∘ residualComplementIso T hUsed ∘ parent) = keys.map ((lab ∘ owner) ∘ fun w => w.val.val) := by
      exact List.map_congr_left (fun w _ => he w)
    rw [he', ← List.map_map, hKeysVal]
    simpa only [List.flatMap_def, lab] using hPerm
  have hW : W ≤ -70 * (Q : ℤ) := reservoirWalkLeast_le hGuard (unmatchedShifts c seed) model.shiftsAllowed
  obtain ⟨f, hFInj, hFColours, hFKeep, hFInterval, hFBalance⟩ :=
    finish_reservoir_nonhub_leaves_linear (G := T) hUsed parent hParent old hInj hSums W (45 * (Q : ℤ)) (13 * (Q : ℤ))
      positive pairs hLeast hOld hColour keys hKeys hCover hShift (by omega) hPos hPairs
  have hCount := reservoir_terminal_site_count T hUsed old hInj keys hKeys hCover
  exact ⟨hPosSum, f, hFInj, hFColours, fun w => ⟨hUsed w.property, hFKeep w⟩,
    by simpa only [lo, hi, hCount, ← Nat.cast_add] using hFInterval, hFBalance⟩

end HarmoniousTrees.Compact.PreparedReservoirModel
