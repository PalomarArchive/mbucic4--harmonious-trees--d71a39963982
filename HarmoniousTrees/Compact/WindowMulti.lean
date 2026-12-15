module

public import HarmoniousTrees.Compact.WindowSingle
public import HarmoniousTrees.Compact.WindowMinimum

@[expose] public section

/-! Complete the multi-hub construction on a dominant trunk. -/

namespace HarmoniousTrees.Compact.HubProfile

variable {n : ℕ → ℕ} {G : ∀ i, SimpleGraph (Fin (n i))} {p : HubProfile n G}

namespace WindowRun

attribute [local irreducible] ordinaryDepth ordinaryDenominator

set_option maxHeartbeats 2500000 in
set_option maxRecDepth 8000 in
theorem multiple (p : HubProfile n G) (labels : MultiHubLabels p.limit) (L B K : ℕ) :
    ∃ C Q : ℕ, ∀ {i} {hT : (G i).IsTree},
      (∀ j, Q*(p.offHubVertices i).card ≤ leafNeighbourCount (G i) (p.hubs i j)) →
      p.WindowRun i L hT labels.root labels.label B K 1 →
      Nonempty (p.OrdinaryIntegerTable i hT labels C Q) := by
  let a : ℤ := labels.A
  let b : ℤ := labels.B
  let D := poolBound (windowWidth K) a b
  obtain ⟨E,hE⟩ := windowFullHeight_linear K B (ordinaryCapacity (windowRatio K) L)
    (ordinaryDepth+1) D B a b 1 (by decide)
  obtain ⟨C,Q,hEnd⟩ := p.finish_saved_forest labels K (pathMinimumCost (D+1) E) (D+1)
  refine ⟨C,max D Q,?_⟩
  intro i hT hSupply S
  let P := S.P
  let h := (p.offHubVertices i).card
  let J := Fin (ordinaryDepth+1) × Fin S.batches
  have hJ : Fintype.card J ≤ h := by simpa [J] using S.cost
  have hHub (j) : p.hubs i j ∈ P.used ∧ P.value (p.hubs i j) = labels.label j := by
    obtain ⟨hu,he⟩ := S.kept _ ((S.tab.use _).mpr (.inl (S.hub_fixed j)))
    exact ⟨hu,he.trans (S.tab.hubValues j)⟩
  obtain ⟨ambient,hTarget,hCount,hOnly,⟨pool⟩⟩ := p.ordinary_pool i hT labels S.hg P hHub
    S.tab.active S.domain S.tab.active_subset J hJ (windowWidth K)
    (fun j => (Nat.mul_le_mul_right h (le_max_left D Q)).trans (hSupply j))
  let held := S.ready.saved
  have hHeld : held ⊆ S.tab.active := S.ready.groups.targetSaved
  have hab : 0 ≤ a*b := by unfold a b; positivity
  obtain ⟨P₁,hPhase⟩ := S.ready.groups.finish pool S.trunk S.gTrunk S.ready.cover
    (fun _ hv => S.tab.active_parent S.hg hv) S.depth S.capacity S.domain
    hTarget (by decide) hab labels.step_distinct S.balanced S.height S.height_nonneg S.bound
  have hAvoid (v) (hv : v ∈ S.tab.matched) : v ∉ ambient := fun he =>
    (Finset.mem_sdiff.mp (hOnly v (S.tab.matched_offHub hv) he)).2 (List.mem_toFinset.mpr hv)
  obtain ⟨P₂,hKeep₂,hPhase₂⟩ := S.tab.restore_pairs S.hg S.heavy_fixed P P₁ S.kept ambient held S.ready.boundary
    (1^(ordinaryDepth+1)) _ (by rw [one_pow]; decide)
    (layerHeight_nonneg (by decide : (0:ℤ) ≤ 1) S.height_nonneg _) (by positivity) hPhase hAvoid hHeld
  have hE' := hE h S.tab.active.card S.tab.requests.reserve.card ambient.card S.positive
    (Finset.card_le_card S.tab.active_subset) S.reserve_size hCount
  have hB₂ (x) (hx : x ∈ P₂.rows.map Prod.snd) : |x| ≤ (E:ℤ)*h := (hPhase₂.bound x hx).trans hE'
  have hKeep : RoundPiece.Keeps P P₂ := by
    intro v hv
    obtain ⟨hu,he⟩ := hPhase.kept v hv
    rw [one_pow,one_mul] at he
    exact ⟨(hKeep₂ _ hu).1,(hKeep₂ _ hu).2.trans he⟩
  have hCard : (ambient ∪ p.offHubVertices i).card ≤ (D+1)*h := by
    rw [Nat.add_mul,one_mul]
    exact (Finset.card_union_le _ _).trans (Nat.add_le_add_right hCount _)
  obtain ⟨P₃,lo,hi,hKeep₃,hAct₃,hBal₃,hBounds₃,hLo,hHi,hSize,hRest⟩ := S.ready.finish_path P₂ hKeep
    (ambient ∪ p.offHubVertices i) (p.offHubVertices i) hPhase₂.domain hPhase₂.covers
    hPhase₂.untouched (hHeld.trans (hTarget.trans Finset.subset_union_left))
    hPhase₂.temporary hPhase₂.balanced h (D+1) E S.positive hCard hB₂
  have hHub₃ (j) : p.hubs i j ∈ P₃.used ∧ P₃.value (p.hubs i j) = labels.label j := by
    obtain ⟨hu,he⟩ := (hKeep.trans hKeep₃) _ (hHub j).1
    exact ⟨hu,he.trans (hHub j).2⟩
  obtain ⟨result⟩ := hEnd i hT S.hg (fun j =>
    (Nat.mul_le_mul_right h (le_max_right D Q)).trans (hSupply j))
    P₃ lo hi hAct₃ hBal₃ hHub₃ hBounds₃ (by simpa only [neg_mul] using hLo) hHi hSize hRest
  exact ⟨result.weaken le_rfl (le_max_right _ _)⟩

end WindowRun
end HarmoniousTrees.Compact.HubProfile

namespace HarmoniousTrees.Compact

open HubProfile

attribute [local irreducible] ordinaryDepth ordinaryDenominator

set_option maxRecDepth 8000 in
theorem window_multi : WindowMultiConstruction := by
  intro n G p labels L
  obtain ⟨C,Q,hC⟩ := WindowRun.multiple p labels L
    (ordinaryMagnitudeBound p.count 0+labels.B) (ordinaryHullLimit L)
  refine ⟨C,Q,batchesDivisor ordinaryDepth (windowRatio (ordinaryHullLimit L)),?_⟩
  intro i hT hSupply h
  obtain ⟨S⟩ := p.prepare_window_run h
  exact hC hSupply S

theorem ordinary_hub_branch : HubBranch true :=
  ordinary_hub_branch_of_constructions (ordinary_single_of_windows window_single)
    (ordinary_multi_of_windows window_multi)

theorem finiteTrees_of_dense (hDense : DenseCompletion) : MainTheoremOnFiniteTrees :=
  finiteTrees_of_dense_and_windows hDense window_single window_multi

end HarmoniousTrees.Compact
