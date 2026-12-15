module

public import HarmoniousTrees.Compact.PaletteColourBalance
public import HarmoniousTrees.Compact.MissingFibre

@[expose] public section

/-! Complete the last nonleaf and carry its reserved colour to subsequent batches. -/

namespace HarmoniousTrees.Compact

open Finset

variable {V G : Type*} [DecidableEq V] [AddCommGroup G] [DecidableEq G]

theorem rainbowOn_insert_of_fresh (T : SimpleGraph V) [DecidableRel T.Adj] (sites : Finset V)
    (label : V → G) (hRainbow : RainbowOn T sites label) {v : V} (hv : v ∉ sites) (z : G)
    (hLabel : z ∉ sites.image label)
    (hEdge : ∀ x ∈ sites, T.Adj v x → z + label x ∉ batchOldColours T sites label) :
    RainbowOn T (insert v sites) (Function.update label v z) := by
  classical
  let f := Function.update label v z
  have hAtV : f v = z := Function.update_self ..
  have hOld {x : V} (hx : x ∈ sites) : f x = label x := by
    have hne : x ≠ v := fun he => hv (he ▸ hx)
    exact Function.update_of_ne hne _ _
  have hNe {x : V} (hx : x ∈ sites) : z ≠ label x := fun h =>
    hLabel (mem_image.mpr ⟨x, hx, h.symm⟩)
  constructor
  · intro a ha b hb he
    change a ∈ insert v sites at ha
    change b ∈ insert v sites at hb
    change f a = f b at he
    rcases mem_insert.mp ha with ha | ha <;> rcases mem_insert.mp hb with hb | hb
    · exact ha.trans hb.symm
    · subst a
      exact (hNe hb ((hAtV.symm.trans he).trans (hOld hb))).elim
    · subst b
      exact (hNe ha ((hAtV.symm.trans he.symm).trans (hOld ha))).elim
    · exact hRainbow.1 ha hb ((hOld ha).symm.trans (he.trans (hOld hb)))
  · intro a b u w ha hb hu hw hab huw he
    change f a + f b = f u + f w at he
    have hClass {x y : V} (hx : x ∈ insert v sites) (hy : y ∈ insert v sites) (hxy : T.Adj x y) :
        (x ∈ sites ∧ y ∈ sites ∧ f x + f y ∈ batchOldColours T sites label) ∨
        ∃ q ∈ sites, T.Adj v q ∧ s(x, y) = s(v, q) ∧ f x + f y = z + label q := by
      rcases mem_insert.mp hx with hx | hx <;> rcases mem_insert.mp hy with hy | hy
      · subst x
        subst y
        exact (T.loopless.irrefl _ hxy).elim
      · subst x
        exact Or.inr ⟨y, hy, hxy, rfl, by rw [hAtV, hOld hy]⟩
      · subst y
        exact Or.inr ⟨x, hx, hxy.symm, Sym2.eq_swap, by rw [hAtV, hOld hx, add_comm]⟩
      · refine Or.inl ⟨hx, hy, ?_⟩
        rw [hOld hx, hOld hy]
        exact mem_image.mpr ⟨(x, y), mem_filter.mpr ⟨mem_product.mpr ⟨hx, hy⟩, hxy⟩, rfl⟩
    rcases hClass ha hb hab with ⟨ha, hb, h₁⟩ | ⟨x, hx, hAdj, h₁, h₁'⟩ <;>
      rcases hClass hu hw huw with ⟨hu, hw, h₂⟩ | ⟨y, hy, hAdy, h₂, h₂'⟩
    · exact hRainbow.2 ha hb hu hw hab huw (by simpa only [hOld ha, hOld hb, hOld hu, hOld hw] using he)
    · exact (hEdge y hy hAdy (h₂' ▸ he ▸ h₁)).elim
    · exact (hEdge x hx hAdj (h₁' ▸ he.symm ▸ h₂)).elim
    · have hEq : x = y := hRainbow.1 hx hy (add_left_cancel (h₁'.symm.trans (he.trans h₂')))
      exact h₁.trans (by rw [hEq]; exact h₂.symm)

theorem batchOldColours_insert (T : SimpleGraph V) [DecidableRel T.Adj] (sites : Finset V)
    (label : V → G) {v : V} (hv : v ∉ sites) (z : G) :
    batchOldColours T (insert v sites) (Function.update label v z) =
      batchOldColours T sites label ∪ ((sites.filter (T.Adj v)).image (fun x => z + label x)) := by
  classical
  let f := Function.update label v z
  have hAtV : f v = z := Function.update_self ..
  have hOld {x : V} (hx : x ∈ sites) : f x = label x := by
    have hne : x ≠ v := fun he => hv (he ▸ hx)
    exact Function.update_of_ne hne _ _
  ext c
  constructor
  · intro hc
    obtain ⟨⟨x, y⟩, hPair, he⟩ := mem_image.mp hc
    obtain ⟨hMem, hAdj⟩ := mem_filter.mp hPair
    obtain ⟨hx, hy⟩ := mem_product.mp hMem
    change x ∈ insert v sites at hx
    change y ∈ insert v sites at hy
    change T.Adj x y at hAdj
    change f x + f y = c at he
    rcases mem_insert.mp hx with hx | hx <;> rcases mem_insert.mp hy with hy | hy
    · subst x
      subst y
      exact (T.loopless.irrefl _ hAdj).elim
    · subst x
      rw [hAtV, hOld hy] at he
      exact mem_union_right _ (mem_image.mpr ⟨y, mem_filter.mpr ⟨hy, hAdj⟩, he⟩)
    · subst y
      rw [hAtV, hOld hx, add_comm] at he
      exact mem_union_right _ (mem_image.mpr ⟨x, mem_filter.mpr ⟨hx, hAdj.symm⟩, he⟩)
    · rw [hOld hx, hOld hy] at he
      exact mem_union_left _ (mem_image.mpr ⟨(x, y), mem_filter.mpr ⟨mem_product.mpr ⟨hx, hy⟩, hAdj⟩, he⟩)
  · intro hc
    rcases mem_union.mp hc with hc | hc
    · obtain ⟨⟨x, y⟩, hPair, he⟩ := mem_image.mp hc
      obtain ⟨hMem, hAdj⟩ := mem_filter.mp hPair
      obtain ⟨hx, hy⟩ := mem_product.mp hMem
      exact mem_image.mpr ⟨(x, y), mem_filter.mpr ⟨mem_product.mpr
        ⟨mem_insert_of_mem hx, mem_insert_of_mem hy⟩, hAdj⟩, by
          change f x + f y = c
          rwa [hOld hx, hOld hy]⟩
    · obtain ⟨x, hx, rfl⟩ := mem_image.mp hc
      obtain ⟨hx, hAdj⟩ := mem_filter.mp hx
      exact mem_image.mpr ⟨(v, x), mem_filter.mpr ⟨mem_product.mpr
        ⟨mem_insert_self _ _, mem_insert_of_mem hx⟩, hAdj⟩, by
          change f v + f x = z + label x
          rw [hAtV, hOld hx]⟩

theorem exists_palette_last_nonleaf [Fintype V] {n : ℕ} [NeZero n]
    (T : SimpleGraph V) [DecidableRel T.Adj] (sites : Finset V) (label : V → ZMod n)
    (hRainbow : RainbowOn T sites label) {v : V} (hv : v ∉ sites) (hDeg : 1 ≤ T.degree v) :
    let rows := sites.image label
    let colours := batchOldColours T sites label
    let neighbours := (sites.filter (T.Adj v)).image label
    let c := reservedColour T sites 1 label
    let w := T.degree v - 1
    rows.card + neighbours.card * colours.card +
      (colours ∩ affineValues (-(w : ZMod n)) c).card * (n / addOrderOf (-(w : ZMod n))) +
      neighbours.card * (w + 1) < n →
    ∃ z : ZMod n, let f := Function.update label v z
      RainbowOn T (insert v sites) f ∧ reservedColour T (insert v sites) 1 f ∉ batchOldColours T (insert v sites) f := by
  intro rows colours neighbours c w hBudget
  obtain ⟨z, hRows, hRes, hEdges⟩ := exists_palette_missing_label rows colours neighbours c w hBudget
  refine ⟨z, rainbowOn_insert_of_fresh T sites label hRainbow hv z hRows (fun x hx hAdj => ?_), ?_⟩
  · exact (hEdges (label x) (mem_image.mpr ⟨x, mem_filter.mpr ⟨hx, hAdj⟩, rfl⟩)).1
  · rw [reservedColour_update_missing T sites label hv z, batchOldColours_insert T sites label hv z]
    have hw : (w : ZMod n) = (T.degree v : ZMod n) - 1 := by
      change ((T.degree v - 1 : ℕ) : ZMod n) = _
      rw [Nat.cast_sub hDeg, Nat.cast_one]
    rw [← hw]
    intro hc
    rcases mem_union.mp hc with hc | hc
    · exact hRes hc
    · obtain ⟨x, hx, he⟩ := mem_image.mp hc
      exact (hEdges (label x) (mem_image.mpr ⟨x, hx, rfl⟩)).2 he

end HarmoniousTrees.Compact
