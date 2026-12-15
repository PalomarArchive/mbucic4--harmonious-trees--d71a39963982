module

public import HarmoniousTrees.TwoHubPruning

@[expose] public section

/-! A finite bound on the vertices outside the two reserved leaf sets. -/

namespace HarmoniousTrees

variable {V : Type*} [Finite V] {G : SimpleGraph V} {g b : V} {M : ℕ}

theorem card_twoHubCore_le_skeleton_mul (hConnected : G.Connected)
    (hg : g ∈ skeletonVertices G)
    (hBound : ∀ w ∈ skeletonVertices G, w ≠ g → w ≠ b → (leafNeighbours G w).ncard ≤ M) :
    Nat.card (twoHubCore G g b) ≤ Nat.card (skeletonVertices G) * (M + 1) := by
  classical
  let spine := (skeletonVertices G).toFinite.toFinset
  let core := (twoHubCore G g b).toFinite.toFinset
  let cluster w := insert w (if w = g ∨ w = b then ∅ else directLeavesFinset G w)
  have hSpineMem (w : V) : w ∈ spine ↔ w ∈ skeletonVertices G :=
    Set.Finite.mem_toFinset _
  have hCover : core ⊆ spine.biUnion cluster := by
    intro v hv
    have hvCore : v ∈ twoHubCore G g b := (Set.Finite.mem_toFinset _).mp hv
    apply Finset.mem_biUnion.mpr
    by_cases hvSpine : v ∈ skeletonVertices G
    · exact ⟨v, (hSpineMem v).mpr hvSpine, Finset.mem_insert_self _ _⟩
    obtain ⟨w, hw, hLeaf⟩ := outside_skeleton_leaf_at_skeleton hConnected hg hvSpine
    have hwg : w ≠ g := by
      rintro rfl
      exact hvCore (Or.inl hLeaf)
    have hwb : w ≠ b := by
      rintro rfl
      exact hvCore (Or.inr hLeaf)
    refine ⟨w, (hSpineMem w).mpr hw, Finset.mem_insert_of_mem ?_⟩
    simpa [hwg, hwb] using mem_directLeavesFinset.mpr hLeaf
  have hCluster (w : V) (hw : w ∈ spine) : (cluster w).card ≤ M + 1 := by
    have hwSpine : w ∈ skeletonVertices G := (hSpineMem w).mp hw
    dsimp only [cluster]
    by_cases hwHub : w = g ∨ w = b
    · simp [hwHub]
    · rw [ite_eq_right hwHub]
      refine (Finset.card_insert_le _ _).trans (Nat.add_le_add_right ?_ 1)
      rw [directLeavesFinset_card]
      exact hBound w hwSpine (fun h => hwHub (Or.inl h)) (fun h => hwHub (Or.inr h))
  change (twoHubCore G g b).ncard ≤ (skeletonVertices G).ncard * (M + 1)
  rw [Set.ncard_eq_toFinset_card, Set.ncard_eq_toFinset_card]
  change core.card ≤ spine.card * (M + 1)
  calc
    _ ≤ (spine.biUnion cluster).card := Finset.card_le_card hCover
    _ ≤ ∑ w ∈ spine, (cluster w).card := Finset.card_biUnion_le
    _ ≤ ∑ _w ∈ spine, (M + 1) := Finset.sum_le_sum hCluster
    _ = _ := by simp

end HarmoniousTrees
