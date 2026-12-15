module

public import HarmoniousTrees.Compact.ReservoirResidualInventory
public import HarmoniousTrees.Compact.ReservoirTerminalGraph
public import HarmoniousTrees.Compact.ReservoirExclusions

@[expose] public section

/-! Identify the residual graph leaves with the unused nonhub leaves in
the combinatorial inventory. -/

namespace HarmoniousTrees.Compact.ReservoirCoreSetup.RequestSeed

open GroupedRankPairs ProviderLayout

variable {V U D : Type*} [Fintype V] [DecidableEq V] [DecidableEq U] [Fintype D]
variable {G : SimpleGraph V} {T : SimpleGraph U} [Finite U]
  [Fintype G.edgeSet] [DecidableRel G.Adj] {g : V}
variable {O : RootedOrientation G g} {hTree : G.IsTree}
variable {hubs candidates : Finset V} {hubLabel : V → ℤ} {Q I B : ℕ}
variable {rank : {v : V // v ∉ hubs} ≃ Rank I}
variable (core : ReservoirCoreSetup O hTree hubs candidates hubLabel (Q : ℤ) I B rank)
variable {available : V → Finset U}

theorem residual_graph_leaf_membership (iso : G ≃g T.induce (skeletonVertices T)) (hT : T.Connected)
    (chosen : D ↪ U) (owner : U → V) (hOwner : ∀ v w, w ∈ available v → owner w = v)
    (hAvailable : ∀ v w, w ∈ available v ↔ IsLeafAt T w (iso v).val)
    (hOutside : ∀ v w, w ∈ available v → w ∉ skeletonVertices T) :
    let used := skeletonVertices T ∪ Set.range chosen
    let excluded := unusedHubLeaves (hubs := hubs) (available := available) chosen
    let picked := (Finset.univ : Finset D).map chosen
    let leftover := (nonhubLeaves core (available := available)).filter (fun w => decide (w ∉ picked))
    used ⊆ excludedᶜ ∧ (∀ w, w ∈ leftover ↔ w ∉ excluded ∧ w ∉ used) := by
  classical
  intro used excluded picked leftover
  have hPicked (w : U) : w ∈ picked ↔ w ∈ Set.range chosen := by
    simp [picked, Finset.mem_map, Set.mem_range]
  have hUsed : used ⊆ excludedᶜ := by
    intro w hw he
    obtain ⟨v, _, hv, hn⟩ := he
    rcases hw with hCore | hPick
    · exact hOutside v w hv hCore
    · exact hn hPick
  refine ⟨hUsed, fun w => ?_⟩
  change w ∈ (nonhubLeaves core (available := available)).filter (fun w => decide (w ∉ picked)) ↔ _
  simp only [List.mem_filter, decide_eq_true_eq, nonhubLeaves_mem]
  constructor
  · rintro ⟨⟨v, hv, hw⟩, hp⟩
    have hNoCore := hOutside v w hw
    have hNoPick : w ∉ Set.range chosen := fun h => hp ((hPicked w).mpr h)
    refine ⟨?_, fun h => h.elim hNoCore hNoPick⟩
    rintro ⟨u, hu, huW, _⟩
    exact hv (((hOwner _ _ hw).symm.trans (hOwner _ _ huW)).symm ▸ hu)
  · rintro ⟨he, hu⟩
    have hNotCore : w ∉ skeletonVertices T := fun h => hu (Or.inl h)
    obtain ⟨p, hp, hLeaf⟩ := outside_skeleton_leaf_at_skeleton hT (iso g).property hNotCore
    let v := iso.symm ⟨p, hp⟩
    have hv : (iso v).val = p := congrArg Subtype.val (iso.toEquiv.apply_symm_apply ⟨p, hp⟩)
    have hAv : w ∈ available v := (hAvailable v w).mpr (hv.symm ▸ hLeaf)
    have hn : w ∉ Set.range chosen := fun h => hu (Or.inr h)
    exact ⟨⟨v, fun hv => he ⟨v, hv, hAv, hn⟩, hAv⟩, fun hp => hn ((hPicked w).mp hp)⟩

theorem residual_graph_leaf_keys (iso : G ≃g T.induce (skeletonVertices T)) (hT : T.Connected)
    (chosen : D ↪ U) (owner : U → V) (hOwner : ∀ v w, w ∈ available v → owner w = v)
    (hAvailable : ∀ v w, w ∈ available v ↔ IsLeafAt T w (iso v).val)
    (hOutside : ∀ v w, w ∈ available v → w ∉ skeletonVertices T) :
    let used := skeletonVertices T ∪ Set.range chosen
    let excluded := unusedHubLeaves (hubs := hubs) (available := available) chosen
    let picked := (Finset.univ : Finset D).map chosen
    let leftover := (nonhubLeaves core (available := available)).filter (fun w => decide (w ∉ picked))
    ∃ keys : List (residualLeaves excluded used), keys.Nodup ∧ (∀ v, v ∈ keys) ∧ keys.map (fun v => v.val.val) = leftover := by
  intro used excluded picked leftover
  have h := residual_graph_leaf_membership core iso hT chosen owner hOwner hAvailable hOutside
  have hNo : leftover.Nodup := (nonhub_leaf_lists_nodup owner hOwner).filter _
  exact residual_leaf_keys leftover hNo h.2

end HarmoniousTrees.Compact.ReservoirCoreSetup.RequestSeed
