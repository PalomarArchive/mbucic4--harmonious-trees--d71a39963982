module

public import HarmoniousTrees.Compact.BranchSingle
public import HarmoniousTrees.Compact.BranchSupply
public import HarmoniousTrees.Compact.BranchMinimum
public import HarmoniousTrees.Compact.TailFinish

@[expose] public section

/-! Complete the multi-hub sibling case. The last reserved packet makes
zero a colour and the remaining bounded forest preserves the missing minimum. -/

namespace HarmoniousTrees.Compact.HubProfile

variable {n : ℕ → ℕ} {G : ∀ i, SimpleGraph (Fin (n i))} {p : HubProfile n G}

def OrdinaryIntegerTable.weaken {i C K C' K' : ℕ} {hT : (G i).IsTree} {labels : MultiHubLabels p.limit}
    (R : p.OrdinaryIntegerTable i hT labels C K) (hc : C ≤ C') (hk : K ≤ K') :
    p.OrdinaryIntegerTable i hT labels C' K' :=
  ⟨R.rows,R.least,R.upper,R.actual,R.balanced,R.covers,R.hubValues,R.range,
    R.span.trans (by exact_mod_cast Nat.mul_le_mul_right (p.offHubVertices i).card hc),
    fun j => (R.draw j).trans (Nat.mul_le_mul_right _ hk)⟩

namespace SiblingPlan

attribute [local irreducible] ordinaryDepth ordinaryDenominator

set_option maxHeartbeats 2500000 in
set_option maxRecDepth 8000 in
theorem multiple (p : HubProfile n G) (labels : MultiHubLabels p.limit) (L B K : ℕ) :
    ∃ C Q : ℕ, ∀ {i} {hT : (G i).IsTree},
      (∀ j, Q*(p.offHubVertices i).card ≤ leafNeighbourCount (G i) (p.hubs i j)) →
      p.SiblingPlan i L hT labels.root labels.label B K 1 →
      Nonempty (p.OrdinaryIntegerTable i hT labels C Q) := by
  let a : ℤ := labels.A
  let b : ℤ := labels.B
  let D := poolBound (closingSize K) a b
  obtain ⟨E,hE⟩ := InitialOrdinaryTable.branchFullHeight_linear K B (ordinaryCapacity 800 L)
    (ordinaryDepth+1) D B a b 1 (by decide)
  obtain ⟨C,Q,hEnd⟩ := p.finish_saved_forest labels (8*K) (3*E+1) (D+1)
  refine ⟨C,max D Q,?_⟩
  intro i hT hSupply S
  obtain ⟨R⟩ := S.repair
  let P := R.P
  let T := ParentDepth.ofTree hT (p.hubs i labels.root)
  let O := RootedOrientation.ofTree hT (p.hubs i labels.root)
  let h := (p.offHubVertices i).card
  let J := Fin (ordinaryDepth+1) × Fin R.batches
  have hJ : Fintype.card J ≤ h := by simpa [J] using R.cost
  have hHub (j) : p.hubs i j ∈ P.used ∧ P.value (p.hubs i j) = labels.label j := by
    obtain ⟨hu,he⟩ := R.kept _ ((S.tab.use _).mpr (.inl (S.hub_fixed j)))
    exact ⟨hu,he.trans (S.tab.hubValues j)⟩
  obtain ⟨ambient,hTarget,hCount,hOnly,⟨pool⟩⟩ := p.ordinary_pool i hT labels S.hg P hHub
    S.tab.active R.domain S.tab.active_subset J hJ (closingSize K)
    (fun j => (Nat.mul_le_mul_right h (le_max_left D Q)).trans (hSupply j))
  let last := S.A.last 0
  have hLast : last ∈ Set.range S.A.last := ⟨0,rfl⟩
  obtain ⟨F,hF,hSpare,hTaken,hOffset⟩ := R.ready last
    (fun he => Set.disjoint_left.mp S.A.repairs_disjoint_last he hLast)
  let starts := (F.rows.map Prod.fst).toFinset
  let held := T.heldSet P.used.toFinset starts
  have hSub : held ⊆ (R.branch last).hull := (R.branch last).held_in_hull F hTaken
  have hHeld : held ⊆ S.tab.active := hSub.trans (R.hull _).2
  have hSize : held.card ≤ 8*K := (Finset.card_le_card hSub).trans (R.hull _).1
  have hDis (j) (hj : j ∉ Set.range S.A.last) : Disjoint held (R.branch j).hull :=
    Disjoint.mono_left hSub (R.disjoint (fun he => hj (he ▸ hLast)))
  have hTrunk (v) (hv : v ∈ S.trunk) : v ∈ P.used :=
    (R.kept _ ((S.tab.use _).mpr (.inl (S.trunkFixed hv)))).1
  have hab : 0 ≤ a*b := by unfold a b; positivity
  obtain ⟨P₁,hPhase⟩ := RetainedBranch.finish_layers (D := T) O
    (fun v => ParentDepth.ofTree_parent_eq hT v.property) P R.actual S.tab.active starts
    S.A R.branch (8*K) R.disjoint R.hull hHeld hDis R.ready R.count pool
    S.trunk S.gTrunk hTrunk (fun _ hv => S.tab.active_parent S.hg hv) S.depth R.capacity R.domain
    hTarget (by decide) hab labels.step_distinct R.balanced S.height S.height_nonneg R.bound
  have hAvoid (v) (hv : v ∈ S.tab.matched) : v ∉ ambient := fun he =>
    (Finset.mem_sdiff.mp (hOnly v (S.tab.matched_offHub hv) he)).2 (List.mem_toFinset.mpr hv)
  obtain ⟨P₂,hKeep₂,hPhase₂⟩ := S.tab.restore_pairs S.hg S.heavy_fixed P P₁ R.kept ambient held ∅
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
  obtain ⟨P₃,hKeep₃,hAct₃,hBal₃,hBounds₃,hDomain₃,hRest⟩ := F.finish_packet P₂ hKeep
    (ambient ∪ p.offHubVertices i) (p.offHubVertices i) held hPhase₂.domain hPhase₂.covers
    hPhase₂.untouched (hHeld.trans (hTarget.trans Finset.subset_union_left))
    hPhase₂.temporary hPhase₂.balanced hF (FreePacket.taken_in_held (D := T) F hSpare)
    hOffset ((E:ℤ)*h) (by positivity) hB₂
  have hHub₃ (j) : p.hubs i j ∈ P₃.used ∧ P₃.value (p.hubs i j) = labels.label j := by
    obtain ⟨hu,he⟩ := (hKeep.trans hKeep₃) _ (hHub j).1
    exact ⟨hu,he.trans (hHub j).2⟩
  have hCard : P₃.used.toFinset.card ≤ (D+1)*h := by
    rw [Nat.add_mul,one_mul]
    exact (Finset.card_le_card (show P₃.used.toFinset ⊆ ambient ∪ p.offHubVertices i from
      fun _ hv => hDomain₃ _ (List.mem_toFinset.mp hv))).trans
      ((Finset.card_union_le _ _).trans (Nat.add_le_add_right hCount _))
  have hPos : 1 ≤ (h:ℤ) := by unfold h; exact_mod_cast S.positive
  obtain ⟨result⟩ := hEnd i hT S.hg (fun j =>
    (Nat.mul_le_mul_right h (le_max_right D Q)).trans (hSupply j))
    P₃ _ _ hAct₃ hBal₃ hHub₃ hBounds₃
    (by change -(((3*E+1:ℕ):ℤ)*(h:ℤ)) ≤ _; push_cast; nlinarith [show 0 ≤ (E:ℤ)*h by positivity])
    (by change _ ≤ ((3*E+1:ℕ):ℤ)*(h:ℤ); push_cast; linarith)
    hCard ((Finset.card_le_card hRest).trans hSize)
  exact ⟨result.weaken le_rfl (le_max_right _ _)⟩

end SiblingPlan
end HarmoniousTrees.Compact.HubProfile
