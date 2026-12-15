module

public import HarmoniousTrees.Compact.PaletteEdgeObservations
public import HarmoniousTrees.Compact.PalettePairTests

@[expose] public section

/-! The tentative incidences of the actual graph use the four quartet probe forms. -/

namespace HarmoniousTrees.Compact

open Finset

variable {V : Type*} [DecidableEq V] {n : ℕ} [NeZero n]

theorem proposed_new_label (new : Finset V) (slot : new ↪ Fin 4)
    (label : V → ZMod n) (d : ZMod n) (p : ZMod n × ZMod n × ZMod n) (x : new) :
    extendQuartet new slot label d p x.val = quartet d p (slot x) := by
  simp only [extendQuartet, dite_eq_left x.property, Subtype.coe_eta]

theorem proposed_old_label (old new : Finset V) (hDisj : Disjoint old new) (slot : new ↪ Fin 4)
    (label : V → ZMod n) (d : ZMod n) (p : ZMod n × ZMod n × ZMod n) (x : old) :
    extendQuartet new slot label d p x.val = label x.val := by
  have hx : x.val ∉ new := disjoint_left.mp hDisj x.property
  simp only [extendQuartet, dite_eq_right hx]

theorem proposed_cross_colour (T : SimpleGraph V) (old new : Finset V) (hDisj : Disjoint old new)
    (slot : new ↪ Fin 4) (label : V → ZMod n) (d : ZMod n) (p : ZMod n × ZMod n × ZMod n)
    (e : BatchEdges T old new) :
    edgeSum (extendQuartet new slot label d p) (paletteBatchEdge T old new e) =
      quartet d p (slot e.val.1) + label e.val.2.val := by
  change extendQuartet new slot label d p e.val.1.val + extendQuartet new slot label d p e.val.2.val = _
  rw [proposed_new_label, proposed_old_label old new hDisj]

theorem simultaneous_colour_probe (T : SimpleGraph V) (old new : Finset V) (hDisj : Disjoint old new)
    (slot : new ↪ Fin 4) (label : V → ZMod n) (d : ZMod n)
    (e : BatchEdges T old new) (parent : new) (hNot : parent.val ∉ paletteBatchEdge T old new e) :
    ∃ test : PalettePairProbe n, ∀ p,
      edgeSum (extendQuartet new slot label d p) (paletteBatchEdge T old new e) -
        extendQuartet new slot label d p parent.val = test.value d p := by
  have hDistinct : slot e.val.1 ≠ slot parent := by
    intro he
    apply hNot
    have h := congrArg Subtype.val (slot.injective he)
    rw [← h]
    exact Sym2.mem_iff.mpr (Or.inl rfl)
  refine ⟨.difference (slot e.val.1) (slot parent) hDistinct (label e.val.2.val), fun p => ?_⟩
  rw [proposed_cross_colour T old new hDisj, proposed_new_label]
  simp only [PalettePairProbe.value]
  abel

theorem simultaneous_label_probe (new : Finset V) (slot : new ↪ Fin 4) (label : V → ZMod n)
    (d : ZMod n) (x parent : new) :
    ∃ test : PalettePairProbe n, ∀ p,
      extendQuartet new slot label d p x.val + extendQuartet new slot label d p parent.val = test.value d p := by
  refine ⟨.sum (slot x) (slot parent) 0, fun p => ?_⟩
  simp only [proposed_new_label, PalettePairProbe.value, add_zero]

theorem new_colour_old_parent_probe (T : SimpleGraph V) (old new : Finset V) (hDisj : Disjoint old new)
    (slot : new ↪ Fin 4) (label : V → ZMod n) (d : ZMod n) (e : BatchEdges T old new) (parent : old) :
    ∃ test : PalettePairProbe n, ∀ p,
      edgeSum (extendQuartet new slot label d p) (paletteBatchEdge T old new e) -
        extendQuartet new slot label d p parent.val = test.value d p := by
  refine ⟨.translated (slot e.val.1) (label e.val.2.val - label parent.val), fun p => ?_⟩
  rw [proposed_cross_colour T old new hDisj, proposed_old_label old new hDisj]
  simp only [PalettePairProbe.value]
  abel

theorem old_colour_new_parent_probe [Fintype V] (T : SimpleGraph V) [DecidableRel T.Adj]
    (old new : Finset V) (hDisj : Disjoint old new) (slot : new ↪ Fin 4)
    (label : V → ZMod n) (d : ZMod n) (e : Sym2 V) (he : e ∈ paletteExposedEdges T old)
    (parent : new) :
    ∃ test : PalettePairProbe n, ∀ p,
      edgeSum (extendQuartet new slot label d p) e - extendQuartet new slot label d p parent.val =
        test.value d p := by
  induction e using Sym2.inductionOn with
  | _ a b =>
    obtain ⟨_, ha, hb⟩ := (mem_paletteExposedEdges T old a b).mp he
    refine ⟨.reflected (slot parent) (label a + label b), fun p => ?_⟩
    change extendQuartet new slot label d p a + extendQuartet new slot label d p b -
      extendQuartet new slot label d p parent.val = (label a + label b) - quartet d p (slot parent)
    rw [proposed_old_label old new hDisj slot label d p ⟨a, ha⟩,
      proposed_old_label old new hDisj slot label d p ⟨b, hb⟩, proposed_new_label]

theorem new_label_old_parent_probe (old new : Finset V) (hDisj : Disjoint old new) (slot : new ↪ Fin 4)
    (label : V → ZMod n) (d : ZMod n) (x : new) (parent : old) :
    ∃ test : PalettePairProbe n, ∀ p,
      extendQuartet new slot label d p x.val + extendQuartet new slot label d p parent.val =
        test.value d p := by
  refine ⟨.translated (slot x) (label parent.val), fun p => ?_⟩
  rw [proposed_new_label, proposed_old_label old new hDisj]
  rfl

theorem old_label_new_parent_probe (old new : Finset V) (hDisj : Disjoint old new) (slot : new ↪ Fin 4)
    (label : V → ZMod n) (d : ZMod n) (x : old) (parent : new) :
    ∃ test : PalettePairProbe n, ∀ p,
      extendQuartet new slot label d p x.val + extendQuartet new slot label d p parent.val =
        test.value d p := by
  obtain ⟨test, h⟩ := new_label_old_parent_probe old new hDisj slot label d parent x
  exact ⟨test, fun p => (add_comm _ _).trans (h p)⟩

end HarmoniousTrees.Compact
