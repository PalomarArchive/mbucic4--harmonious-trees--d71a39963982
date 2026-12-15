module

public import HarmoniousTrees.Compact.DenseHeldPathRepair
public import HarmoniousTrees.Compact.DenseStarModels

@[expose] public section

/-! A simultaneous repair for a full path block and its one or two incoming colours. -/

open Finset
open scoped BigOperators Classical ZMod

namespace HarmoniousTrees.CompactDense

open DenseExact

noncomputable section

variable {n : ℕ} [NeZero n]

namespace PathDraw

abbrev starts (d : ZMod n → PathCoin) := pathStarts densePathLabelSteps d
abbrev sample (d : ZMod n → PathCoin) := pathModel densePathLabelSteps densePathUsedSteps densePathColorSteps d
abbrev Y (d : ZMod n → PathCoin) := sample d 1
abbrev Z (d : ZMod n → PathCoin) := sample d 2
abbrev labels (d : ZMod n → PathCoin) := pathReservedLabels densePathLabelSteps densePathUsedSteps densePathColorSteps d
abbrev colours (d : ZMod n → PathCoin) := pathReservedColours densePathLabelSteps densePathUsedSteps densePathColorSteps d
abbrev repairs (p : ℝ) (d : ZMod n → PathCoin) :=
  VertexPathRepairSuccess densePathLabelSteps densePathUsedSteps densePathColorSteps p d

theorem colour_start {d : ZMod n → PathCoin} {z : ZMod n} (hz : z ∈ Z d) : z ∈ colours d := by
  refine mem_biUnion.mpr ⟨_,hz,mem_image.mpr ⟨0,mem_insert_self _ _,add_zero _⟩⟩

theorem colour_next {d : ZMod n → PathCoin} {z : ZMod n} (hz : z ∈ Z d) : z+2 ∈ colours d :=
  mem_biUnion.mpr ⟨_,hz,mem_image.mpr ⟨2,mem_insert_of_mem (mem_singleton_self _),rfl⟩⟩

theorem repair_offsets (a b : ZMod n) :
    ∃ m ∈ vertexPathRepairMenus densePathColorSteps, ∀ (d : ZMod n → PathCoin) (x : ZMod n),
      x+m.1 ∈ Z d → x+m.2 ∈ Z d → x+a ∈ colours d ∧ x+b ∈ colours d := by
  have hSelf (q : ZMod n) : (q,q) ∈ vertexPathRepairMenus densePathColorSteps := by
    refine mem_filter.mpr ⟨mem_univ _,?_⟩
    simp [blockingOffsets]
  by_cases ha : a = b+2
  · refine ⟨(b,b),hSelf _,fun d x h _ => ⟨?_,colour_start h⟩⟩
    rw [ha,← add_assoc]
    exact colour_next h
  by_cases hb : b = a+2
  · refine ⟨(a,a),hSelf _,fun d x h _ => ⟨colour_start h,?_⟩⟩
    rw [hb,← add_assoc]
    exact colour_next h
  have hOk (u v : ZMod n) (hu : u ≠ v+2) (hv : v ≠ u+2) :
      u-v ∉ blockingOffsets densePathColorSteps := by
    intro h
    obtain ⟨⟨i,j⟩,hij,he⟩ := mem_image.mp (mem_erase.mp h).2
    obtain ⟨hi,hj⟩ := mem_product.mp hij
    change i-j=u-v at he
    simp only [densePathColorSteps,mem_insert,mem_singleton] at hi hj
    rcases hi with rfl|rfl <;> rcases hj with rfl|rfl
    · exact (mem_erase.mp h).1 (he.symm.trans (sub_self _))
    · exact hv (by linear_combination he)
    · exact hu (by linear_combination -he)
    · exact (mem_erase.mp h).1 (he.symm.trans (sub_self _))
  exact ⟨(a,b),mem_filter.mpr ⟨mem_univ _,hOk a b ha hb,hOk b a hb ha⟩,
    fun _ _ h h' => ⟨colour_start h,colour_start h'⟩⟩

set_option maxRecDepth 2500 in
theorem repair (hn : 6 < n) {p : ℝ} {d : ZMod n → PathCoin} (hd : repairs p d)
    (a b : ZMod n) (F : Finset (ZMod n))
    (hRoom : ((6*F.card : ℕ):ℝ) ≤ (n:ℝ)*pathMenuProbability p/2) :
    ∃ x, (∀ t ∈ densePathLabelSteps, x+t ∈ Y d \ F) ∧
      x+a ∈ colours d \ F ∧ x+b ∈ colours d \ F := by
  obtain ⟨m,hm,hUse⟩ := repair_offsets a b
  let C := successfulTrials univ
    (vertexPathRepairEvent densePathLabelSteps densePathUsedSteps densePathColorSteps m) d
  have hC := hd m hm
  change ((univ : Finset (ZMod n)).card:ℝ)*pathMenuProbability p/2 < (C.card:ℝ) at hC
  rw [card_univ,ZMod.card] at hC
  let shifts := insert a (insert b densePathLabelSteps)
  let bad := (shifts ×ˢ F).image (fun q => q.2-q.1)
  have hSh : shifts.card ≤ 6 := by
    have := card_insert_le a (insert b densePathLabelSteps)
    have := card_insert_le b densePathLabelSteps
    have := (densePathStep_cards hn).1
    unfold shifts
    omega
  have hBad : bad.card ≤ 6*F.card :=
    card_image_le.trans (by rw [card_product]; exact Nat.mul_le_mul_right _ hSh)
  obtain ⟨x,hx,hFresh⟩ := exists_mem_notMem_of_card_lt_card
    (hBad.trans_lt (show 6*F.card < C.card by exact_mod_cast hRoom.trans_lt hC))
  obtain ⟨hY,hA,hB⟩ := ((mem_successfulTrials _ _ _ _).mp hx).2
  have hFree (t) (ht : t ∈ shifts) : x+t ∉ F := fun h =>
    hFresh (mem_image.mpr ⟨(t,x+t),mem_product.mpr ⟨ht,h⟩,add_sub_cancel_right _ _⟩)
  obtain ⟨ha,hb⟩ := hUse d x hA hB
  exact ⟨x,fun t ht => mem_sdiff.mpr ⟨hY t (mem_insert_of_mem ht),
    hFree t (mem_insert_of_mem (mem_insert_of_mem ht))⟩,mem_sdiff.mpr ⟨ha,hFree a (mem_insert_self _ _)⟩,
    mem_sdiff.mpr ⟨hb,hFree b (mem_insert_of_mem (mem_insert_self _ _))⟩⟩

end PathDraw

end

end HarmoniousTrees.CompactDense
