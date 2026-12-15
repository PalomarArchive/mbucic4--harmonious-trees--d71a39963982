module

public import HarmoniousTrees.Compact.WindowCosts
public import HarmoniousTrees.Compact.WindowEnds

@[expose] public section

/-! In the one-hub trunk case no saved interval is needed. -/

namespace HarmoniousTrees.Compact.HubProfile.WindowRun

attribute [local irreducible] ordinaryDepth ordinaryDenominator

set_option maxHeartbeats 1400000 in
theorem single (L B K : ℕ) :
    ∃ C : ℕ, ∀ {n : ℕ → ℕ} {G : ∀ i, SimpleGraph (Fin (n i))}
      {p : HubProfile n G} {i} {hT : (G i).IsTree} {j : Fin p.count},
      p.WindowRun i L hT j (fun _ => 0) B K 0 → Nonempty (p.OrdinarySingleTable i hT j C) := by
  let c : ℤ := (windowWidth K).factorial
  have hc : 0 < c := by dsimp only [c]; exact_mod_cast Nat.factorial_pos (windowWidth K)
  obtain ⟨F,hF⟩ := windowFullHeight_linear K B (ordinaryCapacity (windowRatio K) L)
    (ordinaryDepth+1) 1 B 0 1 c hc.le
  refine ⟨2*F,?_⟩
  intro n G p i hT j S
  let pool := TripleSupplies.single (Fin (ordinaryDepth+1) × Fin S.batches) S.P S.tab.active (windowWidth K)
  obtain ⟨P,hPhase⟩ := S.ready.groups.finish pool S.trunk S.gTrunk S.ready.cover
    (fun _ hv => S.tab.active_parent S.hg hv) S.depth S.capacity S.domain
    (Finset.Subset.refl _) hc (by norm_num) (by norm_num) S.balanced S.height S.height_nonneg S.bound
  rw [(S.ready.empty rfl).1,(S.ready.empty rfl).2] at hPhase
  have hPow : 0 < c^(ordinaryDepth+1) := pow_pos hc _
  obtain ⟨Q,_,hQ⟩ := S.tab.restore_pairs S.hg S.heavy_fixed S.P P S.kept S.tab.active ∅ ∅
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

end HarmoniousTrees.Compact.HubProfile.WindowRun

namespace HarmoniousTrees.Compact

attribute [local irreducible] ordinaryDepth ordinaryDenominator

open HubProfile

set_option maxRecDepth 8000 in
theorem window_single : WindowSingleConstruction := by
  intro n G p hk j L
  obtain ⟨C,hC⟩ := HubProfile.WindowRun.single L (ordinaryMagnitudeBound p.count 0+0) (ordinaryHullLimit L)
  refine ⟨C,batchesDivisor ordinaryDepth (windowRatio (ordinaryHullLimit L)),?_⟩
  intro i hT h
  obtain ⟨S⟩ := p.prepare_window_run h
  exact hC S

end HarmoniousTrees.Compact
