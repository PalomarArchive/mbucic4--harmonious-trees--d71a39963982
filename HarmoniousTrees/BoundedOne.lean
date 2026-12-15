module

public import HarmoniousTrees.BoundedOneCounts
public import HarmoniousTrees.BoundedRoutingEventually
public import HarmoniousTrees.BoundedTwoEventually
public import Mathlib.Order.Filter.Ultrafilter.Defs

@[expose] public section

/-! The bounded one-hub corollary, obtained by comparing the two largest
leaf quotas outside the hub along a filter of failures. -/

open Filter Set
open scoped Topology

namespace HarmoniousTrees

private theorem exists_top_two_outside {V : Type*} [Fintype V] (g : V) (q : V → ℕ)
    (hSize : 3 ≤ Fintype.card V) :
    ∃ uv : V × V, g ≠ uv.1 ∧ g ≠ uv.2 ∧ uv.1 ≠ uv.2 ∧ q uv.1 ≤ q uv.2 ∧
      ∀ w, w ≠ g → w ≠ uv.2 → q w ≤ q uv.1 := by
  classical
  let available := (Finset.univ : Finset V).erase g
  have hA : 2 ≤ available.card := by
    have he : available.card + 1 = Fintype.card V := by
      simpa only [available, Finset.card_univ] using Finset.card_erase_add_one (Finset.mem_univ g)
    omega
  obtain ⟨v, hv, hvMax⟩ := available.exists_max_image q (Finset.card_pos.mp (by omega))
  let other := available.erase v
  have hO : 0 < other.card := by
    have he : other.card + 1 = available.card := Finset.card_erase_add_one hv
    omega
  obtain ⟨u, hu, huMax⟩ := other.exists_max_image q (Finset.card_pos.mp hO)
  obtain ⟨huv, huAvail⟩ := Finset.mem_erase.mp hu
  have hug : u ≠ g := (Finset.mem_erase.mp huAvail).1
  have hvg : v ≠ g := (Finset.mem_erase.mp hv).1
  refine ⟨(u, v), hug.symm, hvg.symm, huv, hvMax _ huAvail, ?_⟩
  intro w hwg hwv
  exact huMax w (Finset.mem_erase.mpr ⟨hwv, Finset.mem_erase.mpr ⟨hwg, Finset.mem_univ _⟩⟩)

private noncomputable def topTwoOutside {V : Type*} [Fintype V] (g : V) (q : V → ℕ) : V × V :=
  if h : 3 ≤ Fintype.card V then (exists_top_two_outside g q h).choose else (g, g)

private theorem topTwoOutside_spec {V : Type*} [Fintype V] (g : V) (q : V → ℕ)
    (hSize : 3 ≤ Fintype.card V) :
    let uv := topTwoOutside g q
    g ≠ uv.1 ∧ g ≠ uv.2 ∧ uv.1 ≠ uv.2 ∧ q uv.1 ≤ q uv.2 ∧
      ∀ w, w ≠ g → w ≠ uv.2 → q w ≤ q uv.1 := by
  simpa only [topTwoOutside, dite_eq_left hSize] using (exists_top_two_outside g q hSize).choose_spec

private theorem hub_quota_atTop {ι : Type*} {f : Filter ι} {n h q : ι → ℕ}
    (hSize : Tendsto n f atTop) (hCount : ∀ᶠ i in f, n i = q i + 1 + h i)
    (hSmall : Tendsto (fun i => (h i : ℝ) / (n i : ℝ)) f (𝓝 0)) : Tendsto q f atTop := by
  refine tendsto_atTop.2 (fun m => ?_)
  have hNear : ∀ᶠ i in f, (h i : ℝ) / (n i : ℝ) < 1 / 2 :=
    hSmall.eventually (Iio_mem_nhds (by norm_num))
  filter_upwards [hSize.eventually_ge_atTop (2 * m + 2), hCount, hNear] with i hiLarge hiCount hiSmall
  have hPos : 0 < (n i : ℝ) := by exact_mod_cast (show 0 < n i by omega)
  have hLarge : (2 : ℝ) * m + 2 ≤ n i := by exact_mod_cast hiLarge
  have hSplit : (n i : ℝ) = q i + 1 + h i := by exact_mod_cast hiCount
  have hHalf := (div_lt_iff₀ hPos).mp hiSmall
  exact_mod_cast (show (m : ℝ) ≤ q i by linarith)

/-- A bounded skeleton and a growing, sublinear number of vertices off one
hub's direct leaves eventually give both labellings. -/
theorem eventually_both_of_bounded_one_hub {ι : Type*} {f : Filter ι}
    (n h : ι → ℕ) (G : ∀ i, SimpleGraph (Fin (n i))) (g : ∀ i, Fin (n i))
    (hTree : ∀ᶠ i in f, (G i).IsTree)
    {K : ℕ} (hBound : ∀ᶠ i in f, Nat.card (skeletonVertices (G i)) ≤ K)
    (hCount : ∀ᶠ i in f, n i = (leafNeighbours (G i) (g i)).ncard + 1 + h i)
    (hLarge : Tendsto h f atTop)
    (hSmall : Tendsto (fun i => (h i : ℝ) / (n i : ℝ)) f (𝓝 0)) :
    ∀ᶠ i in f, (∃ label : Fin (n i) → ZMod (n i), IsRainbowBijection (G i) label) ∧
      (∃ label : Fin (n i) → ZMod (n i - 1), IsHarmoniousLabelling (G i) label) := by
  classical
  let q (i : ι) (w : Fin (n i)) := (leafNeighbours (G i) w).ncard
  let both (i : ι) : Prop := (∃ label : Fin (n i) → ZMod (n i), IsRainbowBijection (G i) label) ∧
    (∃ label : Fin (n i) → ZMod (n i - 1), IsHarmoniousLabelling (G i) label)
  show ∀ᶠ i in f, both i
  have hSize : Tendsto n f atTop := by
    refine tendsto_atTop.2 fun m => ?_
    filter_upwards [hLarge.eventually_ge_atTop m, hCount] with i hiLarge hiCount
    omega
  have hGQuota : Tendsto (fun i => q i (g i)) f atTop := hub_quota_atTop hSize hCount hSmall
  let uv (i : ι) := topTwoOutside (g i) (q i)
  let u (i : ι) := (uv i).1
  let v (i : ι) := (uv i).2
  have hSelected : ∀ᶠ i in f, g i ≠ u i ∧ g i ≠ v i ∧ u i ≠ v i ∧ q i (u i) ≤ q i (v i) ∧
      ∀ w, w ≠ g i → w ≠ v i → q i w ≤ q i (u i) := by
    filter_upwards [hSize.eventually_ge_atTop 3] with i hi
    exact topTwoOutside_spec (g i) (q i) (by simpa only [Fintype.card_fin] using hi)
  by_contra hFailure
  let bad : Filter ι := f ⊓ 𝓟 {i | ¬ both i}
  have hFrequent : ∃ᶠ i in f, ¬ both i := by simpa only [Filter.Frequently, not_not] using hFailure
  let _ : NeBot bad := frequently_iff_neBot.mp hFrequent
  let uf := Ultrafilter.of bad
  have hUBad : (uf : Filter ι) ≤ bad := Ultrafilter.of_le bad
  have hUf : (uf : Filter ι) ≤ f := hUBad.trans inf_le_left
  have hFails : ∀ᶠ i in (uf : Filter ι), ¬ both i :=
    Filter.Eventually.filter_mono (hUBad.trans inf_le_right) (mem_principal_self {i | ¬ both i})
  have hQCond : ∀ᶠ i in (uf : Filter ι), q i (u i) ≤ q i (v i) :=
    (hSelected.mono fun _ hi => hi.2.2.2.1).filter_mono hUf
  have hNe : ∀ᶠ i in (uf : Filter ι), g i ≠ v i :=
    (hSelected.mono fun _ hi => hi.2.1).filter_mono hUf
  have hBoth : ∀ᶠ i in (uf : Filter ι), both i := by
    by_cases hBounded : ∃ M : ℕ, ∀ᶠ i in (uf : Filter ι), q i (u i) ≤ M
    · obtain ⟨M, hM⟩ := hBounded
      let deficit (i : ι) := Nat.card (twoHubCore (G i) (g i) (v i))
      have hCoreBound : ∀ᶠ i in (uf : Filter ι), deficit i ≤ K * (M + 1) := by
        have hGCount := (hGQuota.mono_left hUf).eventually_ge_atTop 2
        filter_upwards [hGCount, hSelected.filter_mono hUf, hM, hTree.filter_mono hUf,
          hBound.filter_mono hUf] with i hiG hiSel hiM hiTree hiBound
        have hg : g i ∈ skeletonVertices (G i) := hub_in_skeleton_of_two_direct_leaves (by
          rw [directLeavesFinset_card]
          exact hiG)
        have hCore := card_twoHubCore_le_skeleton_mul hiTree.connected hg
          (fun w _ hwg hwv => (hiSel.2.2.2.2 w hwg hwv).trans hiM)
        exact hCore.trans (Nat.mul_le_mul_right _ hiBound)
      have hCountTwo : ∀ᶠ i in (uf : Filter ι), deficit i + q i (g i) + q i (v i) = n i := by
        filter_upwards [hNe] with i hi
        simpa only [Nat.card_fin] using card_twoHubCore (G := G i) hi
      have hVQuota : Tendsto (fun i => q i (v i)) (uf : Filter ι) atTop := by
        refine tendsto_atTop.2 fun L => ?_
        filter_upwards [(hLarge.mono_left hUf).eventually_ge_atTop (L + K * (M + 1)),
          hCount.filter_mono hUf, hCountTwo, hCoreBound] with i hiLarge hiCount hiCountTwo hiCore
        change n i = q i (g i) + 1 + h i at hiCount
        omega
      let minQuota (i : ι) := min (q i (g i)) (q i (v i))
      have hMin : Tendsto minQuota (uf : Filter ι) atTop := by
        refine tendsto_atTop.2 fun L => ?_
        filter_upwards [(hGQuota.mono_left hUf).eventually_ge_atTop L, hVQuota.eventually_ge_atTop L]
          with i hiG hiV
        exact Nat.le_min.mpr ⟨hiG, hiV⟩
      have hRatio : Tendsto (fun i => (deficit i : ℝ) / (minQuota i : ℝ)) (uf : Filter ι) (𝓝 0) := by
        apply tendsto_bdd_div_atTop_nhds_zero (B := ((K * (M + 1) : ℕ) : ℝ)) (b := 0)
        · exact Eventually.of_forall fun i => Nat.cast_nonneg (deficit i)
        · exact hCoreBound.mono fun i hi => by exact_mod_cast hi
        · exact tendsto_natCast_atTop_atTop.comp hMin
      exact eventually_both_of_bounded_two_hubs n deficit G g v (hTree.filter_mono hUf) hNe
        (hBound.filter_mono hUf) (hSize.mono_left hUf) (hMin.eventually_ge_atTop 1) hCountTwo hRatio
    · have hUQuota : Tendsto (fun i => q i (u i)) (uf : Filter ι) atTop := by
        refine tendsto_atTop.2 fun L => ?_
        rcases uf.em (fun i => q i (u i) ≤ L) with hLe | hGt
        · exact (hBounded ⟨L, hLe⟩).elim
        · exact hGt.mono fun i hi => Nat.le_of_lt (Nat.lt_of_not_ge hi)
      have hDistinct : ∀ᶠ i in (uf : Filter ι), g i ≠ u i ∧ g i ≠ v i ∧ u i ≠ v i :=
        (hSelected.mono fun _ hi => ⟨hi.1, hi.2.1, hi.2.2.1⟩).filter_mono hUf
      exact eventually_both_of_bounded_routing n h G g u v (hTree.filter_mono hUf) hDistinct
        (hBound.filter_mono hUf) (hCount.filter_mono hUf) (hSmall.mono_left hUf) hUQuota hQCond
  obtain ⟨i, hi, hn⟩ := (hBoth.and hFails).exists
  exact hn hi

end HarmoniousTrees
