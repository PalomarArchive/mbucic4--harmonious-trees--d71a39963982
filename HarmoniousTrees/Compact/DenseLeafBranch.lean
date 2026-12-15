module

public import HarmoniousTrees.Compact.DenseLeafScenario

@[expose] public section

/-! Every sufficiently large dense tree with many distinct leaf parents has a rainbow bijection. -/

open Finset
open scoped BigOperators Classical ZMod

namespace HarmoniousTrees.CompactDense

noncomputable section

open Filter

set_option maxHeartbeats 350000 in
theorem eventually_dense_leaf_combine {a b₀ b₁ : ℝ}
    (ha : 0 < a) (hb₀ : a < b₀) (hb₁ : 2*a < b₁)
    (hb₄ : b₀ ≤ 1/10000) (hb₃ : b₁ ≤ 1/10000)
    (hBetween : ∀ᶠ n : ℕ in atTop, 2*(denseFinalSize n b₀:ℝ) ≤ (n:ℝ)^(1-50*(100*b₁))) :
    ∀ᶠ n : ℕ in atTop, ∀ [_hn : NeZero n] (T : SimpleGraph (Fin n)) [DecidableRel T.Adj]
      [Fintype (skeletonVertices T)], T.IsTree →
      (n:ℝ)^(1-a) ≤ (Fintype.card (skeletonVertices T):ℝ) →
      (n:ℝ)^(1-2*a) ≤ ((denseLeafParents T).card:ℝ) →
      ∃ label : Fin n → ZMod n, IsRainbowBijection T label := by
  have hb₂ : a < b₁ := by linarith
  filter_upwards [eventually_denseBounds ha hb₀ hb₄,eventually_denseBounds ha hb₂ hb₃,
    eventually_leaf_frame_rainbow ha hb₀ hb₄,eventually_leaf_frame_rainbow ha hb₂ hb₃,
    eventually_leaf_reserve_room ha hb₁ hb₃,hBetween]
    with n hBounds₀ hBounds₁ hCommon hDispersed hRoom hMark
  intro inst T dT fT hT hI hP
  have H₀ : DenseBounds n a b₀ := hBounds₀
  have H₁ : DenseBounds n a b₁ := hBounds₁
  by_cases hh : ∃ u, 2*denseFinalSize n b₀ ≤ (neighbouringDenseParents T u).card
  · obtain ⟨v,hv,hDeg⟩ := H₀.held_vertex hT (Fintype.card_fin n) hI
    have hm : 1 < denseFinalSize n b₀ := lt_of_lt_of_le (lt_of_lt_of_le (by decide : 1 < 100)
      (Nat.le_mul_of_pos_right 100 H₀.positive)) H₀.final
    obtain ⟨r,marks,hSize,hSub,hv',hr,hne,hAdj⟩ := choose_common_leaf_marks T v _ hm hv hh
    obtain ⟨G,hG⟩ := choose_leaf_frame hT r v hv marks hSub hSize hv' hr hne
    refine hCommon T hT hI r.val v.val G true 0 hDeg (by rw [Nat.cast_zero]; exact Real.rpow_nonneg (by positivity) _) ?_ (fun he => Bool.noConfusion he)
    intro _ x hx
    rw [hG] at hx
    obtain ⟨y,hy,rfl⟩ := mem_image.mp hx
    exact hAdj _ hy
  · obtain ⟨v,hv,hDeg⟩ := H₁.held_vertex hT (Fintype.card_fin n) hI
    obtain ⟨r,marks,hSize,hSub,hv',hr,hne,hAdj⟩ :=
      choose_dispersed_leaf_marks T v (denseFinalSize n b₁) (denseFinalSize n b₀)
        (hRoom _ hP) (fun u => lt_of_not_ge (fun h => hh ⟨u,h⟩))
    obtain ⟨G,hG⟩ := choose_leaf_frame hT r v hv marks hSub hSize hv' hr hne
    refine hDispersed T hT hI r.val v.val G false (2*denseFinalSize n b₀) hDeg
      (by push_cast; exact hMark) (fun he => Bool.noConfusion he) ?_
    intro _ u
    rw [hG]
    have hSub' : ((marks.image Subtype.val).filter (T.Adj u)) ⊆
        (marks.filter (fun v => T.Adj u v.val)).image Subtype.val := by
      intro x hx
      obtain ⟨hx,hA⟩ := mem_filter.mp hx
      obtain ⟨y,hy,rfl⟩ := mem_image.mp hx
      exact mem_image.mpr ⟨_,mem_filter.mpr ⟨hy,hA⟩,rfl⟩
    exact (card_le_card hSub').trans (card_image_le.trans (hAdj u).le)

end

end HarmoniousTrees.CompactDense
