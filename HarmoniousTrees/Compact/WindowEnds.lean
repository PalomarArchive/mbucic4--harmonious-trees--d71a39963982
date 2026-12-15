module

public import HarmoniousTrees.Compact.BranchFromLayer
public import HarmoniousTrees.Compact.BranchMulti
public import HarmoniousTrees.Compact.RemainingCases

@[expose] public section

/-! The layer and sibling case has no remaining assumptions. In the
ordinary hub branch it now suffices to treat the path windows. -/

namespace HarmoniousTrees.Compact

attribute [local irreducible] ordinaryDepth ordinaryDenominator

namespace HubProfile

variable {n : ℕ → ℕ} {G : ∀ i, SimpleGraph (Fin (n i))} {p : HubProfile n G}
  {i L : ℕ} {hT : (G i).IsTree} {j : Fin p.count}

def OrdinarySingleTable.weaken {C C' : ℕ} (R : p.OrdinarySingleTable i hT j C)
    (hc : C ≤ C') : p.OrdinarySingleTable i hT j C' :=
  ⟨R.rows,R.lo,R.hi,R.actual,R.balanced,R.covers,R.range,
    R.span.trans (by exact_mod_cast Nat.mul_le_mul_right (p.offHubVertices i).card hc)⟩

theorem WindowAllocated.mono {B saved M M' : ℕ} {shift : Fin p.count → ℤ}
    (h : p.WindowAllocated i L hT j shift B saved M) (hM : M' ≤ M) :
    p.WindowAllocated i L hT j shift B saved M' := by
  obtain ⟨hHub,H,ends,hH,hL,hCore,hLarge,hRest⟩ := h
  exact ⟨hHub,H,ends,hH,hL,hCore,hM.trans hLarge,hRest⟩

end HubProfile

open HubProfile

def WindowSingleConstruction : Prop :=
  ∀ {n : ℕ → ℕ} {G : ∀ i, SimpleGraph (Fin (n i))} (p : HubProfile n G), p.count=1 →
    ∀ (j : Fin p.count) (L : ℕ), ∃ C M : ℕ, ∀ (i : ℕ) (hT : (G i).IsTree),
      p.WindowAllocated i L hT j (fun _ => 0) (ordinaryMagnitudeBound p.count 0+0) 0 M →
      Nonempty (p.OrdinarySingleTable i hT j C)

def WindowMultiConstruction : Prop :=
  ∀ {n : ℕ → ℕ} {G : ∀ i, SimpleGraph (Fin (n i))} (p : HubProfile n G)
    (labels : MultiHubLabels p.limit) (L : ℕ), ∃ C K M : ℕ, ∀ (i : ℕ) (hT : (G i).IsTree),
      (∀ j, K*(p.offHubVertices i).card ≤ leafNeighbourCount (G i) (p.hubs i j)) →
      p.WindowAllocated i L hT labels.root labels.label (ordinaryMagnitudeBound p.count 0+labels.B) 1 M →
      Nonempty (p.OrdinaryIntegerTable i hT labels C K)

theorem ordinary_single_of_windows (one : WindowSingleConstruction) : OrdinarySingleConstruction := by
  intro n G p hk j L
  obtain ⟨C,M,hWindow⟩ := one p hk j L
  obtain ⟨F,hLayer⟩ := SiblingPlan.single L (ordinaryMagnitudeBound p.count 0+0) (ordinaryHullLimit L)
  refine ⟨max C F,max M (batchesDivisor ordinaryDepth 800),?_⟩
  intro i hT hAlloc
  rcases p.ordinary_split _ _ _ _ _ _ _ _ (le_max_right _ _) hAlloc with hw|hLayerCase
  · obtain ⟨R⟩ := hWindow i hT (hw.mono (le_max_left _ _))
    exact ⟨R.weaken (le_max_left _ _)⟩
  · obtain ⟨S⟩ := hLayerCase
    obtain ⟨R⟩ := hLayer S
    exact ⟨R.weaken (le_max_right _ _)⟩

theorem ordinary_multi_of_windows (many : WindowMultiConstruction) : OrdinaryMultiConstruction := by
  intro n G p labels L
  obtain ⟨C,K,M,hWindow⟩ := many p labels L
  obtain ⟨F,Q,hLayer⟩ := SiblingPlan.multiple p labels L
    (ordinaryMagnitudeBound p.count 0+labels.B) (ordinaryHullLimit L)
  refine ⟨max C F,max K Q,max M (batchesDivisor ordinaryDepth 800),?_⟩
  intro i hT hSupply hAlloc
  rcases p.ordinary_split _ _ _ _ _ _ _ _ (le_max_right _ _) hAlloc with hw|hLayerCase
  · obtain ⟨R⟩ := hWindow i hT
      (fun j => (Nat.mul_le_mul_right _ (le_max_left K Q)).trans (hSupply j)) (hw.mono (le_max_left _ _))
    exact ⟨R.weaken (le_max_left _ _) (le_max_left _ _)⟩
  · obtain ⟨S⟩ := hLayerCase
    obtain ⟨R⟩ := hLayer (fun j => (Nat.mul_le_mul_right _ (le_max_right K Q)).trans (hSupply j)) S
    exact ⟨R.weaken (le_max_right _ _) (le_max_right _ _)⟩

theorem finiteTrees_of_dense_and_windows (hDense : DenseCompletion)
    (one : WindowSingleConstruction) (many : WindowMultiConstruction) : MainTheoremOnFiniteTrees :=
  finiteTrees_of_dense_and_ordinary hDense (ordinary_hub_branch_of_constructions
    (ordinary_single_of_windows one) (ordinary_multi_of_windows many))

end HarmoniousTrees.Compact
