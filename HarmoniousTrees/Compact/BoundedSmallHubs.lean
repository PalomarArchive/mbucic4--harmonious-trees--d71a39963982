module

public import HarmoniousTrees.Compact.HubProfile
public import HarmoniousTrees.BoundedOne

@[expose] public section

/-! The compact hub profile with one or two hubs, using the checked bounded-skeleton cases. -/

namespace HarmoniousTrees.Compact

open Filter Finset
open scoped BigOperators Topology

private theorem eventual_positive_profile_quota {n : ℕ → ℕ} {G : ∀ i, SimpleGraph (Fin (n i))}
    (p : HubProfile n G) (j : Fin p.count) :
    ∀ᶠ i in atTop, 1 ≤ leafNeighbourCount (G i) (p.hubs i j) := by
  filter_upwards [(p.quota_limit j).eventually (Ioi_mem_nhds (p.positive_limit j))] with i hi
  change 0 < (leafNeighbourCount (G i) (p.hubs i j) : ℝ) / n i at hi
  by_contra h
  have he : leafNeighbourCount (G i) (p.hubs i j) = 0 := by omega
  simp [show (leafNeighbourCount (G i) (p.hubs i j) : ℝ) = 0 by exact_mod_cast he] at hi

private theorem leaves_lt_order {n : ℕ} (G : SimpleGraph (Fin n)) (g : Fin n) :
    leafNeighbourCount G g + 1 ≤ n := by
  have hSub : leafNeighbours G g ⊆ ({g} : Set (Fin n))ᶜ :=
    fun _ hw he => (show IsLeafAt G _ _ from hw).ne he
  have h := Set.ncard_le_ncard hSub
  rw [Set.ncard_compl, Set.ncard_singleton, Nat.card_fin] at h
  change leafNeighbourCount G g ≤ _ at h
  have := g.isLt
  omega

theorem eventually_rainbow_of_one_bounded_profile {n : ℕ → ℕ} {G : ∀ i, SimpleGraph (Fin (n i))}
    (hTree : ∀ i, (G i).IsTree)
    (p : HubProfile n G) (hCount : p.count = 1)
    (hGrowing : ∀ j, Tendsto (fun i => (n i : ℝ) - 1 - leafNeighbourCount (G i) (p.hubs i j)) atTop atTop)
    {K : ℕ} (hBound : ∀ᶠ i in atTop, Nat.card (skeletonVertices (G i)) ≤ K) :
    ∀ᶠ i in atTop, ∃ label : Fin (n i) → ZMod (n i), IsRainbowBijection (G i) label := by
  classical
  let j : Fin p.count := ⟨0, p.count_pos⟩
  let g (i : ℕ) := p.hubs i j
  let q (i : ℕ) := leafNeighbourCount (G i) (g i)
  let h (i : ℕ) := n i - 1 - q i
  have hSum (i : ℕ) : (∑ l : Fin p.count, (leafNeighbourCount (G i) (p.hubs i l) : ℝ)) = q i := by
    exact sum_eq_single j (fun l _ hl => False.elim (hl (Fin.ext (by
      change l.val = 0
      have := l.isLt
      omega)))) (by simp)
  have hQ (i : ℕ) : q i + 1 ≤ n i := leaves_lt_order (G i) (g i)
  have hNat (i : ℕ) : n i = q i + 1 + h i := by have := hQ i; unfold h; omega
  have hCast (i : ℕ) : (h i : ℝ) = (n i : ℝ) - 1 - q i := by
    have he : (n i : ℝ) = (q i : ℝ) + 1 + h i := by exact_mod_cast hNat i
    linarith
  have hLarge : Tendsto h atTop atTop := by
    apply tendsto_atTop.mpr
    intro b
    filter_upwards [(hGrowing j).eventually_ge_atTop (b : ℝ)] with i hi
    rw [← hCast i] at hi
    exact_mod_cast hi
  have hOff : Tendsto (fun i => ((n i : ℝ) - q i) / q i) atTop (𝓝 0) := by
    exact (p.off_hub_little_o j).congr (fun i => by rw [hSum i])
  have hSmall : Tendsto (fun i => (h i : ℝ) / (n i : ℝ)) atTop (𝓝 0) := by
    refine tendsto_of_tendsto_of_tendsto_of_le_of_le' tendsto_const_nhds hOff
      (Eventually.of_forall (fun i => by positivity)) ?_
    filter_upwards [eventual_positive_profile_quota p j] with i hi
    have hPos : 0 < (q i : ℝ) := by exact_mod_cast hi
    have hOrder : (q i : ℝ) ≤ n i := by exact_mod_cast (Nat.le_of_succ_le (hQ i))
    have hNum : (h i : ℝ) ≤ (n i : ℝ) - q i := by linarith [hCast i]
    exact (div_le_div_of_nonneg_right hNum (by positivity)).trans
      (div_le_div_of_nonneg_left (sub_nonneg.mpr hOrder) hPos hOrder)
  exact (eventually_both_of_bounded_one_hub n h G g (Eventually.of_forall hTree) hBound
    (Eventually.of_forall hNat) hLarge hSmall).mono (fun _ hi => hi.1)

theorem eventually_rainbow_of_two_bounded_profile {n : ℕ → ℕ} {G : ∀ i, SimpleGraph (Fin (n i))}
    (hn : Tendsto n atTop atTop) (hTree : ∀ i, (G i).IsTree)
    (p : HubProfile n G) (hCount : p.count = 2)
    {K : ℕ} (hBound : ∀ᶠ i in atTop, Nat.card (skeletonVertices (G i)) ≤ K) :
    ∀ᶠ i in atTop, ∃ label : Fin (n i) → ZMod (n i), IsRainbowBijection (G i) label := by
  classical
  let j₀ : Fin p.count := ⟨0, by omega⟩
  let j₁ : Fin p.count := ⟨1, by omega⟩
  have hUnique : j₀ ≠ j₁ := fun h => (by decide : (0 : ℕ) ≠ 1) (congrArg Fin.val h)
  let g (i : ℕ) := p.hubs i j₀
  let b (i : ℕ) := p.hubs i j₁
  let q₀ (i : ℕ) := leafNeighbourCount (G i) (g i)
  let q₁ (i : ℕ) := leafNeighbourCount (G i) (b i)
  let h (i : ℕ) := Nat.card (twoHubCore (G i) (g i) (b i))
  have hNe (i : ℕ) : g i ≠ b i := (p.hubs i).injective.ne hUnique
  have hNat (i : ℕ) : h i + q₀ i + q₁ i = n i := by
    simpa only [Nat.card_fin] using card_twoHubCore (G := G i) (hNe i)
  have hUniv : (univ : Finset (Fin p.count)) = {j₀, j₁} := by
    ext l
    have hl := l.isLt
    have he : l.val = 0 ∨ l.val = 1 := by omega
    simp only [mem_univ, mem_insert, mem_singleton, true_iff]
    exact he.elim (fun h => Or.inl (Fin.ext h)) (fun h => Or.inr (Fin.ext h))
  have hCast (i : ℕ) : (h i : ℝ) = (n i : ℝ) - ∑ l : Fin p.count, (leafNeighbourCount (G i) (p.hubs i l) : ℝ) := by
    rw [hUniv, sum_pair hUnique]
    change (h i : ℝ) = (n i : ℝ) - ((q₀ i : ℝ) + q₁ i)
    have he : (h i : ℝ) + q₀ i + q₁ i = (n i : ℝ) := by exact_mod_cast hNat i
    linarith
  have hA : Tendsto (fun i => (h i : ℝ) / q₀ i) atTop (𝓝 0) :=
    (p.off_hub_little_o j₀).congr (fun i => by rw [hCast i])
  have hB : Tendsto (fun i => (h i : ℝ) / q₁ i) atTop (𝓝 0) :=
    (p.off_hub_little_o j₁).congr (fun i => by rw [hCast i])
  have hSmall : Tendsto (fun i => (h i : ℝ) / (min (q₀ i) (q₁ i) : ℕ)) atTop (𝓝 0) := by
    have hSum : Tendsto (fun i => (h i : ℝ) / q₀ i + (h i : ℝ) / q₁ i) atTop (𝓝 0) := by
      simpa only [add_zero] using hA.add hB
    refine tendsto_of_tendsto_of_tendsto_of_le_of_le tendsto_const_nhds hSum (fun i => by positivity) ?_
    intro i
    change (h i : ℝ) / (min (q₀ i) (q₁ i) : ℕ) ≤ (h i : ℝ) / q₀ i + (h i : ℝ) / q₁ i
    rcases le_total (q₀ i) (q₁ i) with he | he
    · rw [min_eq_left he]
      exact le_add_of_nonneg_right (by positivity)
    · rw [min_eq_right he]
      exact le_add_of_nonneg_left (by positivity)
  have hPos : ∀ᶠ i in atTop, 1 ≤ min (q₀ i) (q₁ i) := by
    filter_upwards [eventual_positive_profile_quota p j₀, eventual_positive_profile_quota p j₁] with i h₀ h₁
    exact le_min h₀ h₁
  exact (eventually_both_of_bounded_two_hubs n h G g b (Eventually.of_forall hTree)
    (Eventually.of_forall hNe) hBound hn hPos (Eventually.of_forall hNat) hSmall).mono (fun _ hi => hi.1)

end HarmoniousTrees.Compact
