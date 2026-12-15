module

public import HarmoniousTrees.Compact.DensePathRepairSites
public import HarmoniousTrees.Compact.DensePathGeometry

@[expose] public section

/-! Choose the two held leaves and the spare colour from the path-model catalogue. -/

open Finset
open scoped Classical

namespace HarmoniousTrees.CompactDense

noncomputable section

variable {n : ℕ} [NeZero n]

private theorem path_color_blocking_offsets {d : ZMod n} (h : d ∈ blockingOffsets (densePathColorSteps (n := n))) :
    d=2 ∨ d= -2 := by
  obtain ⟨⟨x,y⟩,hxy,rfl⟩ := mem_image.mp (mem_erase.mp h).2
  obtain ⟨hx,hy⟩ := mem_product.mp hxy
  simp only [densePathColorSteps,mem_insert,mem_singleton] at hx hy
  rcases hx with rfl | rfl <;> rcases hy with rfl | rfl
  · exact ((mem_erase.mp h).1 (sub_self _)).elim
  · exact Or.inr (zero_sub _)
  · exact Or.inl (sub_zero _)
  · exact ((mem_erase.mp h).1 (sub_self _)).elim

set_option maxRecDepth 3000 in
theorem choose_dense_held_path_leaves {p : ℝ} (draw : ZMod n → PathCoin)
    (hDraw : VertexPathRepairSuccess densePathLabelSteps densePathUsedSteps densePathColorSteps p draw)
    (a₁ a₂ c₀ : ZMod n) (forbidden : Finset (ZMod n))
    (hRoom : ((3*(forbidden.card+3) : ℕ) : ℝ) ≤ (n : ℝ)*pathMenuProbability p/2) :
    let P := pathModel densePathLabelSteps densePathUsedSteps densePathColorSteps draw
    ∃ x y : ZMod n,
      x ∈ P 1 \ forbidden ∧ y ∈ P 1 \ forbidden ∧ x ≠ y ∧
      x+a₁ ∈ P 2 \ forbidden ∧ y+a₂ ∈ P 2 \ forbidden ∧ c₀+x+y ∈ P 2 \ forbidden ∧
      x+a₁ ≠ y+a₂ ∧ x+a₁ ≠ c₀+x+y ∧ y+a₂ ≠ c₀+x+y := by
  intro P
  let extra : Finset (ZMod n) := {a₂-c₀,a₂-c₀+2,a₂-c₀-2}
  let F := forbidden ∪ extra
  have hF : F.card ≤ forbidden.card+3 := by
    have h₁ := card_insert_le (a₂-c₀+2) ({a₂-c₀-2} : Finset (ZMod n))
    have h₂ := card_insert_le (a₂-c₀) ({a₂-c₀+2,a₂-c₀-2} : Finset (ZMod n))
    rw [card_singleton] at h₁
    exact (card_union_le _ _).trans (Nat.add_le_add le_rfl (show extra.card ≤ 3 by dsimp only [extra]; omega))
  have hAA : (a₁,a₁) ∈ vertexPathRepairMenus (densePathColorSteps (n := n)) := by
    refine mem_filter.mpr ⟨mem_univ _,?_⟩
    simp [blockingOffsets]
  obtain ⟨x,hX,hXA,_⟩ := fresh_path_vertex_repair densePathLabelSteps densePathUsedSteps densePathColorSteps
    draw hDraw a₁ a₁ hAA F ((by exact_mod_cast Nat.mul_le_mul_left 3 hF : ((3*F.card : ℕ) : ℝ) ≤ _).trans hRoom)
  have hDiff : c₀+x-a₂ ≠ 0 ∧ c₀+x-a₂ ≠ 2 ∧ c₀+x-a₂ ≠ -2 := by
    refine ⟨fun h => ?_,fun h => ?_,fun h => ?_⟩
    · exact (mem_sdiff.mp hX).2 (mem_union_right _ (mem_insert.mpr (Or.inl (by linear_combination h))))
    · exact (mem_sdiff.mp hX).2 (mem_union_right _ (mem_insert_of_mem (mem_insert.mpr (Or.inl (by linear_combination h)))))
    · exact (mem_sdiff.mp hX).2 (mem_union_right _ (mem_insert_of_mem (mem_insert_of_mem (mem_singleton.mpr (by linear_combination h)))))
  have hPairs : (a₂,c₀+x) ∈ vertexPathRepairMenus (densePathColorSteps (n := n)) := by
    refine mem_filter.mpr ⟨mem_univ _,fun h => ?_,fun h => ?_⟩
    · rcases path_color_blocking_offsets h with he | he
      · exact hDiff.2.2 (by linear_combination -he)
      · exact hDiff.2.1 (by linear_combination -he)
    · exact (path_color_blocking_offsets h).elim hDiff.2.1 hDiff.2.2
  let F' := insert x (insert (x+a₁) forbidden)
  have hF' : F'.card ≤ forbidden.card+3 := by
    have h := (card_insert_le x (insert (x+a₁) forbidden)).trans
      (Nat.add_le_add_right (card_insert_le (x+a₁) forbidden) 1)
    dsimp only [F']
    omega
  obtain ⟨y,hY,hYA,hC⟩ := fresh_path_vertex_repair densePathLabelSteps densePathUsedSteps densePathColorSteps
    draw hDraw a₂ (c₀+x) hPairs F' ((by exact_mod_cast Nat.mul_le_mul_left 3 hF' : ((3*F'.card : ℕ) : ℝ) ≤ _).trans hRoom)
  have hR : y+(c₀+x)=c₀+x+y := add_comm _ _
  have hFs : forbidden ⊆ F := subset_union_left
  have hFs' : forbidden ⊆ F' := fun _ h => mem_insert_of_mem (mem_insert_of_mem h)
  rw [hR] at hC
  refine ⟨x,y,sdiff_subset_sdiff Subset.rfl hFs hX,sdiff_subset_sdiff Subset.rfl hFs' hY,?_,
    sdiff_subset_sdiff Subset.rfl hFs hXA,sdiff_subset_sdiff Subset.rfl hFs' hYA,sdiff_subset_sdiff Subset.rfl hFs' hC,
    ?_,?_,?_⟩
  · exact fun h => (mem_sdiff.mp hY).2 (h ▸ mem_insert_self x _)
  · exact fun h => (mem_sdiff.mp hYA).2 (h ▸ mem_insert_of_mem (mem_insert_self (x+a₁) forbidden))
  · exact fun h => (mem_sdiff.mp hC).2 (h ▸ mem_insert_of_mem (mem_insert_self (x+a₁) forbidden))
  · exact fun h => hDiff.1 (by linear_combination -h)

end

end HarmoniousTrees.CompactDense
