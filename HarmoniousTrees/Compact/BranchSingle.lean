module

public import HarmoniousTrees.Compact.BranchStart
public import HarmoniousTrees.Compact.OrdinaryEnds

@[expose] public section

/-! In the single-hub sibling case, all layers can be closed after
scaling by one common factorial per level. -/

namespace HarmoniousTrees.Compact.HubProfile.SiblingPlan

attribute [local irreducible] ordinaryDepth ordinaryDenominator

def closingSize (K : ℕ) := 8*K+2^(8*K)

set_option maxHeartbeats 1400000 in
theorem single (L B K : ℕ) :
    ∃ C : ℕ, ∀ {n : ℕ → ℕ} {G : ∀ i, SimpleGraph (Fin (n i))}
      {p : HubProfile n G} {i} {hT : (G i).IsTree} {j : Fin p.count},
      p.SiblingPlan i L hT j (fun _ => 0) B K 0 → Nonempty (p.OrdinarySingleTable i hT j C) := by
  let c : ℤ := (closingSize K).factorial
  have hc : 0 < c := by dsimp only [c]; exact_mod_cast Nat.factorial_pos (closingSize K)
  obtain ⟨F,hF⟩ := InitialOrdinaryTable.branchFullHeight_linear K B (ordinaryCapacity 800 L)
    (ordinaryDepth+1) 1 B 0 1 c hc.le
  refine ⟨2*F,?_⟩
  intro n G p i hT j S
  obtain ⟨R⟩ := S.repair
  let D := ParentDepth.ofTree hT (p.hubs i j)
  let O := RootedOrientation.ofTree hT (p.hubs i j)
  let pool := TripleSupplies.single (Fin (ordinaryDepth+1) × Fin R.batches) R.P S.tab.active (closingSize K)
  have hTrunk (v) (hv : v ∈ S.trunk) : v ∈ R.P.used :=
    (R.kept _ ((S.tab.use _).mpr (.inl (S.trunkFixed hv)))).1
  obtain ⟨P,hPhase⟩ := RetainedBranch.finish_layers (D := D) O
    (fun v => ParentDepth.ofTree_parent_eq hT v.property) R.P R.actual S.tab.active ∅
    S.A R.branch (8*K) R.disjoint R.hull (by simp) (by simp) R.ready R.count pool
    S.trunk S.gTrunk hTrunk (fun _ hv => S.tab.active_parent S.hg hv) S.depth R.capacity R.domain
    (Finset.Subset.refl _) hc (by norm_num) (by norm_num) R.balanced S.height S.height_nonneg R.bound
  rw [ParentDepth.heldSet_empty] at hPhase
  have hPow : 0 < c^(ordinaryDepth+1) := pow_pos hc _
  obtain ⟨Q,_,hQ⟩ := S.tab.restore_pairs S.hg S.heavy_fixed R.P P R.kept S.tab.active ∅ ∅
    (c^(ordinaryDepth+1)) _ hPow (layerHeight_nonneg hc.le S.height_nonneg _) (by positivity)
    hPhase (fun _ hv ha => (Finset.mem_sdiff.mp ha).2 (List.mem_toFinset.mpr hv)) (Finset.empty_subset _)
  let h := (p.offHubVertices i).card
  have hLow := Finset.card_le_card S.tab.active_subset
  have hHeight := hF h S.tab.active.card S.tab.requests.reserve.card S.tab.active.card
    S.positive hLow S.reserve_size (by simpa using hLow)
  let upper := (F:ℤ)*h
  refine ⟨⟨Q,-upper,upper,hQ.temporary,hQ.balanced,
    fun v hv => hQ.covers v hv (Finset.notMem_empty _),?_,?_⟩⟩
  · intro x hx
    exact abs_le.mp ((hQ.bound x hx).trans hHeight)
  · change upper - -upper ≤ ((2*F*h : ℕ):ℤ)
    unfold upper
    push_cast
    linarith

end HarmoniousTrees.Compact.HubProfile.SiblingPlan
