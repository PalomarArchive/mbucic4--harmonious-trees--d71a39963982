module

public import HarmoniousTrees.Compact.BoundedRouting
public import HarmoniousTrees.Compact.HubProfile

@[expose] public section

/-! Pass from positive quota limits to the finite compact routing thresholds. -/

namespace HarmoniousTrees.Compact

open BoundedSkeletonResidues Filter
open scoped BigOperators Topology

private theorem eventually_fixed_lt_of_ratio {ι : Type*} {l : Filter ι} {n f : ι → ℝ} {L : ℝ}
    (hn : Tendsto n l atTop) (hRatio : Tendsto (fun i => f i / n i) l (𝓝 L)) (hL : 0 < L)
    (C : ℝ) : ∀ᶠ i in l, C < f i := by
  have hRatio' := hRatio.eventually (Ioi_mem_nhds (show L / 2 < L by linarith))
  have hn' := hn.eventually_ge_atTop (max (1 : ℝ) (C / (L / 2)))
  filter_upwards [hRatio',hn'] with i hr hsize
  have hPos : 0 < n i := by have h := (le_max_left _ _).trans hsize; linarith
  have hScale : (L / 2) * n i < f i := (lt_div_iff₀ hPos).mp hr
  have hC := (div_le_iff₀ (show 0 < L/2 by positivity)).mp ((le_max_right _ _).trans hsize)
  linarith

private def vertexSplit (s : ℕ) : Vertex s ≃ Fin 3 ⊕ Fin s where
  toFun
    | .hub => .inl 0
    | .u => .inl 1
    | .v => .inl 2
    | .ordinary i => .inr i
  invFun
    | .inl i => if i = 0 then .hub else if i = 1 then .u else .v
    | .inr i => .ordinary i
  left_inv := by intro c; cases c <;> rfl
  right_inv := by
    rintro (i | i)
    · fin_cases i <;> rfl
    · rfl

private theorem sum_vertex_split {s : ℕ} (f : Vertex s → ℝ) :
    (∑ c, f c) = f .hub + f .u + f .v + ∑ i : Fin s, f (.ordinary i) := by
  have h := (Equiv.sum_comp (vertexSplit s).symm f).symm
  simpa [Fintype.sum_sum_type,Fin.sum_univ_three,vertexSplit] using h

/-- Bounded routing with a fixed coding of the nonleaves and three positive
quota limits. The limits of the other direct-leaf quotas may be zero. -/
theorem eventually_rainbow_of_compact_coded_limits {ι : Type*} {l : Filter ι}
    {n : ι → ℕ} (G : ∀ i, SimpleGraph (Fin (n i))) {s : ℕ}
    (e : ∀ i, skeletonVertices (G i) ≃ Vertex s)
    (hTree : ∀ i, (G i).IsTree) (hn : Tendsto n l atTop)
    (lim : Vertex s → ℝ) (hNonneg : ∀ c, 0 ≤ lim c)
    (hOrder₁ : lim .v ≤ lim .u) (hOrder₂ : lim .u ≤ lim .hub) (hPos : 0 < lim .v)
    (hLimits : ∀ c, Tendsto (fun i =>
      (leafNeighbourCount (G i) ((e i).symm c).val : ℝ) / (n i : ℝ)) l (𝓝 (lim c))) :
    ∀ᶠ i in l, ∃ label : Fin (n i) → ZMod (n i), IsRainbowBijection (G i) label := by
  classical
  obtain ⟨P⟩ := exists_hub_palette (fun i : Fin s => lim (.ordinary i)) hPos hOrder₁ hOrder₂
    (fun i => hNonneg (.ordinary i))
  let A := P.parameters.A
  let B := P.parameters.B
  let K := P.rayWidth
  let total (i : ι) := fullCoreShift (G i) (P.label ∘ e i)
  let W := (B : ℝ) * lim .v - (A : ℝ) * lim .u +
    ∑ c : Fin s, (P.ordinaryLabel c : ℝ) * lim (.ordinary c)
  let q (i : ι) (j : Vertex s) := leafNeighbourCount (G i) ((e i).symm j).val
  have hWpos : 0 < W := P.displacement.1
  have hWle : W ≤ lim .hub := P.displacement.2.1.trans P.displacement.2.2
  have hBreal : (1 : ℝ) ≤ B := by
    have h := P.parameters.A_pos.trans P.parameters.B_gt
    exact_mod_cast (show (1 : ℤ) ≤ B by dsimp [B]; omega)
  have hN : Tendsto (fun i => (n i : ℝ)) l atTop := tendsto_natCast_atTop_atTop.comp hn
  have hWlim : Tendsto (fun i => (total i : ℝ) / (n i : ℝ)) l (𝓝 W) := by
    have hsum := tendsto_finsetSum (Finset.univ : Finset (Vertex s))
      (fun j _ => (hLimits j).const_mul (P.label j : ℝ))
    have hLim : (∑ j, (P.label j : ℝ) * lim j) = W := by
      rw [sum_vertex_split,P.label_zero,P.label_u,P.label_v]
      simp only [Int.cast_zero,zero_mul,zero_add,Int.cast_neg,P.label_ordinary]
      dsimp [W,B,A]
      ring
    rw [← hLim]
    refine hsum.congr (fun i => ?_)
    let : Fintype (skeletonVertices (G i)) := Fintype.ofFinite _
    have hTotal : total i = ∑ j : Vertex s, P.label j * q i j := by
      have h := Equiv.sum_comp (e i) (fun j : Vertex s => P.label j * (q i j : ℤ))
      simpa [total,fullCoreShift,q,Function.comp_def] using h
    rw [hTotal]
    push_cast
    rw [Finset.sum_div]
    apply Finset.sum_congr rfl
    intro j _
    rw [mul_div_assoc]
  let margin (i : ι) : ℝ := (B : ℝ) * (q i .hub : ℝ) - ((B : ℝ) - 1) * total i
  have hMarginRatio : Tendsto (fun i => margin i / (n i : ℝ)) l
      (𝓝 ((B : ℝ) * lim .hub - ((B : ℝ) - 1) * W)) := by
    apply (((hLimits .hub).const_mul (B : ℝ)).sub (hWlim.const_mul ((B : ℝ) - 1))).congr
    intro i
    simp only [margin,sub_div,mul_div_assoc,q]
  have hHubPos : 0 < lim .hub := hPos.trans_le (hOrder₁.trans hOrder₂)
  have hMarginPos : 0 < (B : ℝ) * lim .hub - ((B : ℝ) - 1) * W := by
    have h := mul_le_mul_of_nonneg_left hWle (show 0 ≤ (B : ℝ) - 1 by linarith)
    linarith
  have hU := eventually_fixed_lt_of_ratio hN (hLimits .u) (hPos.trans_le hOrder₁) (K.toNat : ℝ)
  have hV := eventually_fixed_lt_of_ratio hN (hLimits .v) hPos (K.toNat : ℝ)
  have hShift := eventually_fixed_lt_of_ratio hN hWlim hWpos
    ((2*A+B*K : ℤ) : ℝ)
  have hMargin := eventually_fixed_lt_of_ratio hN hMarginRatio hMarginPos
    ((B*K+(B-1)*(B*K+B^3) : ℤ) : ℝ)
  filter_upwards [hU,hV,hShift,hMargin] with i hu hv hShift' hMargin'
  let g := (e i).symm .hub
  let u := (e i).symm .u
  let v := (e i).symm .v
  have hu' : K.toNat ≤ leafNeighbourCount (G i) u.val := by exact_mod_cast hu.le
  have hv' : K.toNat ≤ leafNeighbourCount (G i) v.val := by exact_mod_cast hv.le
  have hShift'' : 2*A+B*K < total i := by exact_mod_cast hShift'
  have hMargin'' : B*K+(B-1)*(B*K+B^3) <
      B*(q i .hub : ℤ)-(B-1)*total i := by
    unfold margin at hMargin'
    exact_mod_cast hMargin'
  have hBudget : B*K+(B-1)*(total i+B*K+B^3) ≤ B*(q i .hub : ℤ) := by nlinarith
  have h := rainbow_of_compact_coded_skeleton P (hTree i) g u v (e i)
    ((e i).apply_symm_apply _) ((e i).apply_symm_apply _) ((e i).apply_symm_apply _)
    hu' hv' hShift'' hBudget
  have hNCard : Nat.card (Fin (n i)) = n i := by simp
  exact Eq.mp (congrArg (fun m : ℕ => ∃ label : Fin (n i) → ZMod m,
    IsRainbowBijection (G i) label) hNCard) h

end HarmoniousTrees.Compact
