module

public import HarmoniousTrees.Compact.OrdinaryAllocated
public import HarmoniousTrees.Compact.OrdinaryTableFinish
public import HarmoniousTrees.Compact.HubBranches
public import HarmoniousTrees.Compact.ReservoirEnvelope

@[expose] public section

/-! The ordinary branch only needs finite row constructions on the allocated
places. The profile limits supply the margins for the leaves and the modulus. -/

namespace HarmoniousTrees.Compact

open Filter
open scoped Topology Classical

namespace HubProfile

variable {n : ℕ → ℕ} {G : ∀ i, SimpleGraph (Fin (n i))} (p : HubProfile n G)

structure OrdinarySingleTable (i : ℕ) (hT : (G i).IsTree) (j : Fin p.count) (C : ℕ) where
  rows : PartialRows (ParentDepth.ofTree hT (p.hubs i j)).parent (p.hubs i j)
  lo : ℤ
  hi : ℤ
  actual : rows.temporary = ∅
  balanced : rows.Balanced 0
  covers : ∀ v ∈ p.offHubVertices i, v ∈ rows.used
  range : ∀ x ∈ rows.rows.map Prod.snd, x ∈ Set.Icc lo hi
  span : hi-lo ≤ (C*(p.offHubVertices i).card : ℕ)

theorem OrdinarySingleTable.finish {p : HubProfile n G} {i : ℕ} {hT : (G i).IsTree}
    {j : Fin p.count} {C : ℕ} (R : p.OrdinarySingleTable i hT j C) (hk : p.count=1)
    (hSmall : C*(p.offHubVertices i).card < n i) :
    ∃ label : Fin (n i) → ZMod (n i), IsRainbowBijection (G i) label := by
  letI : NeZero (n i) := ⟨Nat.ne_of_gt (Nat.zero_lt_of_lt (p.hubs i j).isLt)⟩
  have hLeaf (v) (hv : v ∉ R.rows.used) : IsLeafAt (G i) v (p.hubs i j) := by
    have he : v ∉ p.offHubVertices i := fun h => hv (R.covers v h)
    have hIn : v ∈ Finset.univ.biUnion (fun k => directLeavesFinset (G i) (p.hubs i k)) := by
      by_contra h
      exact he (Finset.mem_sdiff.mpr ⟨Finset.mem_univ _,h⟩)
    obtain ⟨k,_,h⟩ := Finset.mem_biUnion.mp hIn
    have hkj : k=j := Fin.ext (by omega)
    subst k
    exact mem_directLeavesFinset.mp h
  have hs : R.hi-R.lo < (n i : ℤ) := R.span.trans_lt (by exact_mod_cast hSmall)
  exact PartialRows.finish_ordinary_one_hub (Nat.card_fin _) hT (RootedOrientation.ofTree hT (p.hubs i j))
    (fun v => ParentDepth.ofTree_parent_eq hT v.property) R.rows R.actual R.balanced hLeaf R.range hs

theorem eventually_ordinary_leaf_supply (hn : Tendsto n atTop atTop) (K : ℕ) :
    ∀ᶠ i in atTop, ∀ j : Fin p.count,
      K*(p.offHubVertices i).card ≤ leafNeighbourCount (G i) (p.hubs i j) := by
  rw [Filter.eventually_all]
  intro j
  filter_upwards [p.eventually_offHub_small hn (1/((K:ℝ)+1)) (by positivity) j] with i h
  have h' : ((p.offHubVertices i).card:ℝ) * (K+1) < leafNeighbourCount (G i) (p.hubs i j) := by
    rw [one_div,inv_mul_eq_div] at h
    exact (lt_div_iff₀ (by positivity : 0 < (K:ℝ)+1)).mp h
  have h'' : (K:ℝ)*(p.offHubVertices i).card ≤ leafNeighbourCount (G i) (p.hubs i j) := by
    linarith [Nat.cast_nonneg (α := ℝ) (p.offHubVertices i).card]
  exact_mod_cast h''

end HubProfile

def OrdinarySingleConstruction : Prop :=
  ∀ {n : ℕ → ℕ} {G : ∀ i, SimpleGraph (Fin (n i))} (p : HubProfile n G), p.count=1 →
    ∀ (j : Fin p.count) (L : ℕ), ∃ C M : ℕ, ∀ (i : ℕ) (hT : (G i).IsTree),
      p.OrdinaryAllocated i L hT j (fun _ => 0) 0 0 M →
      Nonempty (p.OrdinarySingleTable i hT j C)

def OrdinaryMultiConstruction : Prop :=
  ∀ {n : ℕ → ℕ} {G : ∀ i, SimpleGraph (Fin (n i))} (p : HubProfile n G)
    (labels : MultiHubLabels p.limit) (L : ℕ), ∃ C K M : ℕ, ∀ (i : ℕ) (hT : (G i).IsTree),
      (∀ j, K*(p.offHubVertices i).card ≤ leafNeighbourCount (G i) (p.hubs i j)) →
      p.OrdinaryAllocated i L hT labels.root labels.label labels.B 1 M →
      Nonempty (p.OrdinaryIntegerTable i hT labels C K)

theorem ordinary_hub_branch_of_constructions (one : OrdinarySingleConstruction)
    (many : OrdinaryMultiConstruction) : HubBranch true := by
  intro n G hn hTree p _hStar hGrowing hFew
  change p.SmallHeavy at hFew
  by_cases hk : p.count=1
  · let j : Fin p.count := ⟨0,p.count_pos⟩
    obtain ⟨L,hL⟩ := p.eventually_ordinary_one_hub_allocated hn hTree hGrowing hFew hk j
    obtain ⟨C,M,hBuild⟩ := one p hk j L
    apply Filter.Eventually.frequently
    filter_upwards [hL M,p.eventually_reservoir_span_small hn C] with i hAlloc hSpan
    obtain ⟨table⟩ := hBuild i (hTree i) hAlloc
    exact table.finish hk hSpan
  · obtain ⟨labels⟩ := exists_multi_hub_labels p.limit p.positive_limit (by have := p.count_pos; omega)
    obtain ⟨L,hL⟩ := p.eventually_ordinary_multi_hub_allocated hn hTree hGrowing hFew labels
    obtain ⟨C,K,M,hBuild⟩ := many p labels L
    apply Filter.Eventually.frequently
    apply p.eventually_rainbow_of_ordinary_tables hn hTree labels (C := C) (K := K)
    filter_upwards [hL M,p.eventually_ordinary_leaf_supply hn K] with i hAlloc hSupply
    exact hBuild i (hTree i) hSupply hAlloc

end HarmoniousTrees.Compact
