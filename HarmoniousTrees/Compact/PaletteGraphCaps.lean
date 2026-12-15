module

public import HarmoniousTrees.Compact.PaletteGraphIncidence
public import HarmoniousTrees.Compact.PalettePartnerCaps

@[expose] public section

/-! Bound a batch's weighted incidences using its earlier label and colour occupancies. -/

namespace HarmoniousTrees.Compact

open Finset

variable {V I : Type*} [Fintype V] [DecidableEq V] [DecidableEq I]
variable {n : ℕ} [NeZero n]

theorem RainbowOn.exposed_colour_injective (T : SimpleGraph V) [DecidableRel T.Adj]
    (sites : Finset V) (label : V → ZMod n) (h : RainbowOn T sites label) :
    Set.InjOn (edgeSum label) (paletteExposedEdges T sites) := by
  intro e he f hf hef
  induction e using Sym2.inductionOn with
  | _ a b =>
    induction f using Sym2.inductionOn with
    | _ c d =>
      obtain ⟨hab, ha, hb⟩ := (mem_paletteExposedEdges T sites a b).mp he
      obtain ⟨hcd, hc, hd⟩ := (mem_paletteExposedEdges T sites c d).mp hf
      exact h.2 ha hb hc hd hab hcd hef

private theorem old_edge_observation (T : SimpleGraph V) [DecidableRel T.Adj]
    (old new : Finset V) (hDisj : Disjoint old new) (slot : new ↪ Fin 4) (label : V → ZMod n)
    (d : ZMod n) (p : ZMod n × ZMod n × ZMod n) (e : Sym2 V) (he : e ∈ paletteExposedEdges T old) :
    edgeSum (extendQuartet new slot label d p) e = edgeSum label e := by
  induction e using Sym2.inductionOn with
  | _ a b =>
    obtain ⟨_, ha, hb⟩ := (mem_paletteExposedEdges T old a b).mp he
    change extendQuartet new slot label d p a + extendQuartet new slot label d p b = label a + label b
    rw [proposed_old_label old new hDisj slot label d p ⟨a, ha⟩,
      proposed_old_label old new hDisj slot label d p ⟨b, hb⟩]

theorem rowPalette_old_type_new_edges_cap (T : SimpleGraph V) [DecidableRel T.Adj]
    (old new : Finset V) (hDisj : Disjoint old new) (slot : new ↪ Fin 4) (label : V → ZMod n)
    (hPast : RainbowOn T old label) (d : ZMod n) (p : ZMod n × ZMod n × ZMod n)
    (r : ℕ) (centre step : ZMod n) (parent : I ↪ V) (types : Finset I)
    (hTypes : ∀ i ∈ types, parent i ∈ old)
    (weight : I → ℝ) {M : ℝ} {B : ℕ} (hM : 0 ≤ M) (hWeight : ∀ i ∈ types, weight i ≤ M)
    (hProbe : ∀ b, (old.image label ∩ shiftSegment r b step).card ≤ B)
    (edges : Finset (Sym2 V)) :
    paletteIncidenceScore types edges weight
      (rowPaletteTest (extendQuartet new slot label d p) parent (shiftSegment r centre step)) ≤
      edges.card * B * M := by
  classical
  apply paletteIncidenceScore_column_le types edges weight _ hM hWeight
  intro e _
  let next := extendQuartet new slot label d p
  have hInj : Set.InjOn (label ∘ parent) types := fun i hi k hk h =>
    parent.injective (hPast.1 (hTypes i hi) (hTypes k hk) h)
  have hSub : types.image (label ∘ parent) ⊆ old.image label := by
    intro x hx
    obtain ⟨i, hi, rfl⟩ := mem_image.mp hx
    exact mem_image_of_mem _ (hTypes i hi)
  apply palette_partners_reflect_le types (label ∘ parent) hInj (old.image label) hSub
    r centre step (edgeSum next e) hProbe
  intro i hi hHit
  have he := proposed_old_label old new hDisj slot label d p ⟨parent i, hTypes i hi⟩
  change next (parent i) = label (parent i) at he
  change edgeSum next e - label (parent i) ∈ shiftSegment r centre step
  rw [← he]
  exact hHit.2

theorem rowPalette_new_type_old_edges_cap (T : SimpleGraph V) [DecidableRel T.Adj]
    (old new : Finset V) (hDisj : Disjoint old new) (slot : new ↪ Fin 4) (label : V → ZMod n)
    (hPast : RainbowOn T old label) (d : ZMod n) (p : ZMod n × ZMod n × ZMod n)
    (r : ℕ) (centre step : ZMod n) (parent : I → V) (types : Finset I)
    (weight : I → ℝ) {M : ℝ} {B : ℕ} (hM : 0 ≤ M) (hWeight : ∀ i ∈ types, weight i ≤ M)
    (hProbe : ∀ b, (batchOldColours T old label ∩ shiftSegment r b step).card ≤ B) :
    paletteIncidenceScore types (paletteExposedEdges T old) weight
      (rowPaletteTest (extendQuartet new slot label d p) parent (shiftSegment r centre step)) ≤
      types.card * B * M := by
  classical
  apply paletteIncidenceScore_row_le types _ weight _ hM hWeight
  intro i _
  let next := extendQuartet new slot label d p
  apply palette_partners_translate_le (paletteExposedEdges T old) (edgeSum label)
    (hPast.exposed_colour_injective T old label) (batchOldColours T old label)
    ((paletteExposedEdges_colours T old label).subset)
    r centre step (-next (parent i)) hProbe
  intro e he hHit
  rw [← old_edge_observation T old new hDisj slot label d p e he, ← sub_eq_add_neg]
  exact hHit.2

theorem columnPalette_old_type_new_vertices_cap (T : SimpleGraph V)
    (old new : Finset V) (hDisj : Disjoint old new) (slot : new ↪ Fin 4) (label : V → ZMod n)
    (hPast : RainbowOn T old label) (d : ZMod n) (p : ZMod n × ZMod n × ZMod n)
    (r : ℕ) (centre step : ZMod n) (parent : I ↪ V) (types : Finset I)
    (hTypes : ∀ i ∈ types, parent i ∈ old)
    (weight : I → ℝ) {M : ℝ} {B : ℕ} (hM : 0 ≤ M) (hWeight : ∀ i ∈ types, weight i ≤ M)
    (hProbe : ∀ b, (old.image label ∩ shiftSegment r b step).card ≤ B) :
    paletteIncidenceScore types new weight
      (columnPaletteTest (extendQuartet new slot label d p) parent (shiftSegment r centre step)) ≤
      new.card * B * M := by
  classical
  apply paletteIncidenceScore_column_le types new weight _ hM hWeight
  intro x _
  let next := extendQuartet new slot label d p
  have hInj : Set.InjOn (label ∘ parent) types := fun i hi k hk h =>
    parent.injective (hPast.1 (hTypes i hi) (hTypes k hk) h)
  have hSub : types.image (label ∘ parent) ⊆ old.image label := by
    intro y hy
    obtain ⟨i, hi, rfl⟩ := mem_image.mp hy
    exact mem_image_of_mem _ (hTypes i hi)
  apply palette_partners_translate_le types (label ∘ parent) hInj (old.image label) hSub r centre step (next x) hProbe
  intro i hi hHit
  change label (parent i) + next x ∈ _
  rw [add_comm, ← proposed_old_label old new hDisj slot label d p ⟨parent i, hTypes i hi⟩]
  exact hHit

theorem columnPalette_new_type_old_vertices_cap (old new : Finset V)
    (hDisj : Disjoint old new) (slot : new ↪ Fin 4) (label : V → ZMod n)
    (hPast : Set.InjOn label old) (d : ZMod n) (p : ZMod n × ZMod n × ZMod n)
    (r : ℕ) (centre step : ZMod n) (parent : I → V) (types : Finset I)
    (weight : I → ℝ) {M : ℝ} {B : ℕ} (hM : 0 ≤ M) (hWeight : ∀ i ∈ types, weight i ≤ M)
    (hProbe : ∀ b, (old.image label ∩ shiftSegment r b step).card ≤ B) :
    paletteIncidenceScore types old weight
      (columnPaletteTest (extendQuartet new slot label d p) parent (shiftSegment r centre step)) ≤
      types.card * B * M := by
  classical
  apply paletteIncidenceScore_row_le types old weight _ hM hWeight
  intro i _
  let next := extendQuartet new slot label d p
  apply palette_partners_translate_le old label hPast (old.image label) (Subset.refl _)
    r centre step (next (parent i)) hProbe
  intro x hx hHit
  rw [← proposed_old_label old new hDisj slot label d p ⟨x, hx⟩]
  exact hHit

end HarmoniousTrees.Compact
