module

public import HarmoniousTrees.Compact.PaletteSchedule
public import HarmoniousTrees.Compact.PaletteIncrementLaw

@[expose] public section

/-! The palette schedule can reject bad digit increments at each exposure. -/

namespace HarmoniousTrees.Compact

open Finset DenseExact RankedAffine

variable {V : Type*} [DecidableEq V] {n : ℕ} [NeZero n]

theorem exists_palette_schedule_with_good_increments (T : SimpleGraph V) [DecidableRel T.Adj]
    (initial : V → ZMod n) (prescribed : Finset V) (hInitial : RainbowOn T prescribed initial)
    (batch : ℕ → Finset V) (slot : ∀ j, batch j ↪ Fin 4) (d : ℕ → ZMod n) (k : ℕ)
    (hDisj : ∀ j < k, Disjoint (stageVertices prescribed batch j) (batch j))
    (hIndependent : ∀ j < k, ∀ u ∈ batch j, ∀ v ∈ batch j, ¬ T.Adj u v)
    (hBudget : ∀ j < k, ∀ label : V → ZMod n,
      let old := stageVertices prescribed batch j
      let E := BatchEdges T old (batch j)
      2 * (4 * (old.image label).card + Fintype.card E * (batchOldColours T old label).card +
        16 + (Fintype.card E) ^ 2) ≤ Fintype.card (ZMod n))
    (bad : Finset (ZMod n)) (hBad : 8 * bad.card ≤ n) :
    ∃ next : ∀ j, (Fin j → ZMod n × ZMod n × ZMod n) → FiniteLaw (ZMod n × ZMod n × ZMod n),
      (∀ j history f, (∀ p, 0 ≤ f p) → (next j history).expect f ≤
        4 * (FiniteLaw.uniform (ZMod n × ZMod n × ZMod n)).expect f) ∧
      ∀ j ≤ k, ∀ history, supportedHistory next j history →
        RainbowOn T (stageVertices prescribed batch j)
          (paletteScheduleLabel initial batch slot d j history) ∧
        ∀ i : Fin j,
          quartet (d i) (history i) 1 - quartet (d i) (history i) 0 ∉ bad ∧
          quartet (d i) (history i) 3 - quartet (d i) (history i) 2 ∉ bad := by
  classical
  obtain ⟨base, hDom, hSupport⟩ := exists_palette_schedule_law T initial prescribed hInitial
    batch slot d k hDisj hIndependent hBudget
  have hTest (j : ℕ) (history : Fin j → ZMod n × ZMod n × ZMod n) :=
    exists_increment_tested_law (base j history) (d j) bad (hDom j history) hBad
  choose next hNext hCost using hTest
  have hKeep (j : ℕ) (history : Fin j → ZMod n × ZMod n × ZMod n) (h : supportedHistory next j history) :
      supportedHistory base j history ∧ ∀ i : Fin j,
        quartet (d i) (history i) 1 - quartet (d i) (history i) 0 ∉ bad ∧
        quartet (d i) (history i) 3 - quartet (d i) (history i) 2 ∉ bad := by
    induction j with
    | zero => exact ⟨trivial, fun i => i.elim0⟩
    | succ j ih =>
      obtain ⟨hPast, hWeight⟩ := h
      obtain ⟨hBase, hPrev⟩ := ih (Fin.init history) hPast
      obtain ⟨hLast, hInc⟩ := hNext j (Fin.init history) (history (Fin.last j)) hWeight
      refine ⟨⟨hBase, hLast⟩, fun i => ?_⟩
      by_cases hi : i.val = j
      · have he : i = Fin.last j := Fin.ext hi
        exact he.symm ▸ hInc
      · let i₀ : Fin j := ⟨i.val, by have := i.isLt; omega⟩
        exact hPrev i₀
  exact ⟨next, hCost, fun j hj history hp =>
    ⟨hSupport j hj history (hKeep j history hp).1, (hKeep j history hp).2⟩⟩

end HarmoniousTrees.Compact
