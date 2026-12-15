module

public import HarmoniousTrees.Compact.PaletteMissingStep
public import HarmoniousTrees.Compact.ShiftSampling

@[expose] public section

/-! Expose an inactive leaf and avoid the reserved missing colour. -/

namespace HarmoniousTrees.Compact

open Finset DenseExact TradePlacement

variable {V G : Type*} [DecidableEq V] [AddCommGroup G] [Fintype G] [DecidableEq G]

theorem exists_palette_leaf_law (T : SimpleGraph V) [DecidableRel T.Adj] (sites : Finset V)
    (label : V → G) (hRainbow : RainbowOn T sites label) {v p : V} (hv : v ∉ sites) (_hp : p ∈ sites)
    (hLeaf : IsLeafAt T v p) (c : G) (hc : c ∉ batchOldColours T sites label)
    (hBudget : 2 * ((sites.image label).card + (insert c (batchOldColours T sites label)).card) ≤ Fintype.card G) :
    ∃ law : FiniteLaw G,
      (∀ z, 0 < law.weight z →
        RainbowOn T (insert v sites) (Function.update label v z) ∧
        c ∉ batchOldColours T (insert v sites) (Function.update label v z)) ∧
      ∀ f : G → ℝ, (∀ z, 0 ≤ f z) → law.expect f ≤ 2 * (FiniteLaw.uniform G).expect f := by
  classical
  let shape (colour : Bool) : Finset G := if colour then {label p} else {0}
  let blocked (colour : Bool) : Finset G := if colour then insert c (batchOldColours T sites label) else sites.image label
  have hCard : 2 * (∑ colour, (shape colour).card * (blocked colour).card) ≤ Fintype.card G := by
    simpa only [Fintype.sum_bool, shape, blocked, ite_true, Bool.false_eq_true, ite_false, card_singleton,
      one_mul, Nat.add_comm] using hBudget
  obtain ⟨law, hSupport, hDom⟩ := exists_legal_shift_law shape blocked hCard
  refine ⟨law, fun z hz => ?_, hDom⟩
  have hRow : z ∉ sites.image label := by
    intro h
    have hIn : z ∈ translated (shape false) z := by simp [shape, translated]
    exact disjoint_left.mp (hSupport z hz false) hIn h
  have hCol : z + label p ∉ insert c (batchOldColours T sites label) := by
    intro h
    have hIn : z + label p ∈ translated (shape true) z := by simp [shape, translated, add_comm]
    exact disjoint_left.mp (hSupport z hz true) hIn h
  have hEdges (x : V) (_ : x ∈ sites) (hx : T.Adj v x) : z + label x ∉ batchOldColours T sites label := by
    rw [hLeaf.2 x hx]
    exact fun hm => hCol (mem_insert_of_mem hm)
  refine ⟨rainbowOn_insert_of_fresh T sites label hRainbow hv z hRow hEdges, ?_⟩
  rw [batchOldColours_insert T sites label hv z]
  intro h
  rcases mem_union.mp h with h | h
  · exact hc h
  · obtain ⟨x, hx, he⟩ := mem_image.mp h
    have hxp := hLeaf.2 x (mem_filter.mp hx).2
    exact hCol (mem_insert.mpr (Or.inl (hxp ▸ he)))

section ReservedColour

variable [Fintype V] {n : ℕ} [NeZero n]

omit [Fintype G] [AddCommGroup G] [DecidableEq G] in
theorem reservedColour_inactive_leaf (T : SimpleGraph V) [DecidableRel T.Adj] (sites : Finset V)
    (label : V → ZMod n) {v p : V} (hv : v ∉ sites) (hLeaf : IsLeafAt T v p) (z : ZMod n) :
    reservedColour T (insert v sites) 1 (Function.update label v z) = reservedColour T sites 1 label := by
  have hDeg : T.degree v = 1 := by
    rw [← SimpleGraph.card_neighborFinset_eq_degree]
    have he : T.neighborFinset v = {p} := by
      ext x
      exact (T.mem_neighborFinset v x).trans ⟨fun h => mem_singleton.mpr (hLeaf.2 x h),
        fun h => (mem_singleton.mp h).symm ▸ hLeaf.1⟩
    rw [he, card_singleton]
  rw [reservedColour_update_missing T sites label hv z, hDeg, Nat.cast_one, sub_self, zero_mul, sub_zero]

end ReservedColour
end HarmoniousTrees.Compact
