module

public import HarmoniousTrees.Compact.BoundedRoutingLimits

@[expose] public section

/-! Extract the compact bounded-number-of-nonleaves branch without passing
any limit assumptions to the theorem caller. -/

namespace HarmoniousTrees.Compact

open BoundedSkeletonResidues Filter
open scoped Topology

/-- The compact bounded-routing lemma. The three displayed vertices may
vary with the tree. Only their ordering and the uniform positive fraction
of leaves at the third are needed. -/
theorem eventually_rainbow_of_compact_bounded_skeleton
    {n : ℕ → ℕ} (G : ∀ i, SimpleGraph (Fin (n i))) (hTree : ∀ i, (G i).IsTree)
    (hn : Tendsto n atTop atTop) {K : ℕ}
    (hCard : ∀ᶠ i in atTop, Nat.card (skeletonVertices (G i)) ≤ K)
    (g u v : ∀ i, Fin (n i))
    (hDistinct : ∀ᶠ i in atTop, g i ≠ u i ∧ g i ≠ v i ∧ u i ≠ v i)
    (hOrder : ∀ᶠ i in atTop, leafNeighbourCount (G i) (v i) ≤ leafNeighbourCount (G i) (u i) ∧
      leafNeighbourCount (G i) (u i) ≤ leafNeighbourCount (G i) (g i))
    {δ : ℝ} (hδ : 0 < δ)
    (hRich : ∀ᶠ i in atTop, δ * (n i : ℝ) ≤ (leafNeighbourCount (G i) (v i) : ℝ)) :
    ∀ᶠ i in atTop, ∃ label : Fin (n i) → ZMod (n i), IsRainbowBijection (G i) label := by
  classical
  let Good (i : ℕ) : Prop :=
    g i ∈ skeletonVertices (G i) ∧ u i ∈ skeletonVertices (G i) ∧ v i ∈ skeletonVertices (G i) ∧
    (g i ≠ u i ∧ g i ≠ v i ∧ u i ≠ v i) ∧
    (leafNeighbourCount (G i) (v i) ≤ leafNeighbourCount (G i) (u i) ∧
      leafNeighbourCount (G i) (u i) ≤ leafNeighbourCount (G i) (g i)) ∧
    δ * (n i : ℝ) ≤ (leafNeighbourCount (G i) (v i) : ℝ) ∧
    Nat.card (skeletonVertices (G i)) ≤ K
  have hGood : ∀ᶠ i in atTop, Good i := by
    have hNreal : Tendsto (fun i => (n i : ℝ)) atTop atTop := tendsto_natCast_atTop_atTop.comp hn
    filter_upwards [hNreal.eventually_ge_atTop ((2 : ℝ)/δ), hDistinct,hOrder,hRich,hCard] with i hNI hd ho hr hc
    have h2 := (div_le_iff₀ hδ).mp hNI
    have hv' : 2 ≤ leafNeighbourCount (G i) (v i) := by
      have h : (2 : ℝ) ≤ (leafNeighbourCount (G i) (v i) : ℝ) := by nlinarith
      exact_mod_cast h
    have hu' := hv'.trans ho.1
    have hg' := hu'.trans ho.2
    refine ⟨hub_in_skeleton_of_two_direct_leaves ?_, hub_in_skeleton_of_two_direct_leaves ?_,
      hub_in_skeleton_of_two_direct_leaves ?_,hd,ho,hr,hc⟩ <;>
      rw [directLeavesFinset_card] <;> assumption
  let Bad (i : ℕ) : Prop := ¬ ∃ label : Fin (n i) → ZMod (n i), IsRainbowBijection (G i) label
  by_contra h
  have hBadGood : ∃ᶠ i in atTop, Bad i ∧ Good i :=
    (not_eventually.mp h : ∃ᶠ i in atTop, Bad i).and_eventually hGood
  have hFixed : ∃ k : Fin (K + 1), ∃ᶠ i in atTop,
      (Bad i ∧ Good i) ∧ Nat.card (skeletonVertices (G i)) = k.val := by
    by_contra hNo
    have hEv (k : Fin (K + 1)) : ∀ᶠ i in atTop,
        ¬ ((Bad i ∧ Good i) ∧ Nat.card (skeletonVertices (G i)) = k.val) := by
      exact not_frequently.mp (fun h' => hNo ⟨k,h'⟩)
    have hAll : ∀ᶠ i in atTop, ∀ k : Fin (K + 1),
        ¬ ((Bad i ∧ Good i) ∧ Nat.card (skeletonVertices (G i)) = k.val) := by
      simpa only [Set.mem_univ, true_implies] using
        (Set.finite_univ : (Set.univ : Set (Fin (K+1))).Finite).eventually_all.mpr (fun k _ => hEv k)
    have hFalse : ∃ᶠ i : ℕ in atTop, False := (hBadGood.and_eventually hAll).mono fun i hi =>
      hi.2 ⟨Nat.card (skeletonVertices (G i)), Nat.lt_succ_of_le hi.1.2.2.2.2.2.2.2⟩ ⟨hi.1,rfl⟩
    simp at hFalse
  obtain ⟨k,hk⟩ := hFixed
  obtain ⟨φ,hφ,hφGood⟩ := extraction_of_frequently_atTop hk
  let H (i : ℕ) := G (φ i)
  let gn (i : ℕ) : skeletonVertices (H i) := ⟨g (φ i),(hφGood i).1.2.1⟩
  let un (i : ℕ) : skeletonVertices (H i) := ⟨u (φ i),(hφGood i).1.2.2.1⟩
  let vn (i : ℕ) : skeletonVertices (H i) := ⟨v (φ i),(hφGood i).1.2.2.2.1⟩
  have hDist (i : ℕ) : gn i ≠ un i ∧ gn i ≠ vn i ∧ un i ≠ vn i := by
    obtain ⟨a,b,c⟩ := (hφGood i).1.2.2.2.2.1
    exact ⟨fun h => a (congrArg Subtype.val h),fun h => b (congrArg Subtype.val h),
      fun h => c (congrArg Subtype.val h)⟩
  have hK3 : 3 ≤ k.val := by
    let f : Fin 3 → skeletonVertices (H 0) := Fin.cases (gn 0) (Fin.cases (un 0) (fun _ => vn 0))
    have hf : Function.Injective f := by
      intro a b he
      obtain ⟨hgu,hgv,huv⟩ := hDist 0
      fin_cases a <;> fin_cases b <;>
        first
        | rfl
        | exact (hgu he).elim
        | exact (hgv he).elim
        | exact (huv he).elim
        | exact (hgu he.symm).elim
        | exact (hgv he.symm).elim
        | exact (huv he.symm).elim
    have h₁ := Nat.card_le_card_of_injective f hf
    rw [Nat.card_fin,show Nat.card (skeletonVertices (H 0)) = k.val from (hφGood 0).2] at h₁
    exact h₁
  let s := k.val - 3
  have hCoding (i : ℕ) :
      ∃ e : skeletonVertices (H i) ≃ Vertex s, e (gn i) = .hub ∧ e (un i) = .u ∧ e (vn i) = .v :=
    exists_vertex_coding (gn i) (un i) (vn i) (hDist i).1 (hDist i).2.1 (hDist i).2.2
      ((hφGood i).2.trans (by dsimp [s]; omega))
  choose e heG heU heV using hCoding
  let q (i : ℕ) (c : Vertex s) : ℝ :=
    (leafNeighbourCount (H i) ((e i).symm c).val : ℝ) / (n (φ i) : ℝ)
  have hNpos (i : ℕ) : 0 < (n (φ i) : ℝ) := by
    have hh := (g (φ i)).isLt
    exact_mod_cast (show 0 < n (φ i) by omega)
  have hRange (i : ℕ) : q i ∈ Set.pi Set.univ (fun _ : Vertex s => Set.Icc (0 : ℝ) 1) := by
    intro c _
    refine ⟨by dsimp [q]; positivity,?_⟩
    have h : leafNeighbourCount (H i) ((e i).symm c).val ≤ n (φ i) := by
      have h' := Set.ncard_le_ncard (Set.subset_univ (leafNeighbours (H i) ((e i).symm c).val))
      simpa [Set.ncard_univ,Nat.card_fin] using h'
    exact (div_le_one (hNpos i)).mpr (by exact_mod_cast h)
  obtain ⟨lim,hl,ψ,hψ,hConv⟩ := (isCompact_univ_pi (fun _ : Vertex s => isCompact_Icc)).isSeqCompact hRange
  have hlim (c : Vertex s) : Tendsto (fun i => q (ψ i) c) atTop (𝓝 (lim c)) :=
    tendsto_pi_nhds.mp hConv c
  have hNonneg (c : Vertex s) : 0 ≤ lim c := (Set.mem_pi.mp hl c (Set.mem_univ _)).1
  have hAtG (i) : (e i).symm .hub = gn i := (Equiv.symm_apply_eq _).mpr (heG i).symm
  have hAtU (i) : (e i).symm .u = un i := (Equiv.symm_apply_eq _).mpr (heU i).symm
  have hAtV (i) : (e i).symm .v = vn i := (Equiv.symm_apply_eq _).mpr (heV i).symm
  have hOrder₁ : lim .v ≤ lim .u := le_of_tendsto_of_tendsto' (hlim .v) (hlim .u) fun i => by
    have hh := (hφGood (ψ i)).1.2.2.2.2.2.1.1
    simp only [q,hAtV,hAtU]
    exact div_le_div_of_nonneg_right (by exact_mod_cast hh) (hNpos _).le
  have hOrder₂ : lim .u ≤ lim .hub := le_of_tendsto_of_tendsto' (hlim .u) (hlim .hub) fun i => by
    have hh := (hφGood (ψ i)).1.2.2.2.2.2.1.2
    simp only [q,hAtG,hAtU]
    exact div_le_div_of_nonneg_right (by exact_mod_cast hh) (hNpos _).le
  have hLimRich : δ ≤ lim .v := le_of_tendsto_of_tendsto' tendsto_const_nhds (hlim .v) fun i => by
    have hh := (hφGood (ψ i)).1.2.2.2.2.2.2.1
    simp only [q,hAtV]
    exact (le_div_iff₀ (hNpos _)).mpr hh
  have hEvent := eventually_rainbow_of_compact_coded_limits (fun i => H (ψ i)) (fun i => e (ψ i))
    (fun i => hTree _) (hn.comp (hφ.comp hψ).tendsto_atTop)
    lim hNonneg hOrder₁ hOrder₂ (hδ.trans_le hLimRich) hlim
  obtain ⟨i,hi⟩ := hEvent.exists
  exact (hφGood (ψ i)).1.1 hi

end HarmoniousTrees.Compact
