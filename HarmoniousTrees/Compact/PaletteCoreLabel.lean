module

public import HarmoniousTrees.Compact.PaletteCoreSchedule
public import HarmoniousTrees.Compact.PaletteObservations

@[expose] public section

/-! Expose the core, respecting each digit relation and all prescribed occupancy tests. -/

namespace HarmoniousTrees.Compact

open Finset DenseExact RankedAffine

variable {V G : Type*} [Fintype V] [DecidableEq V] [AddCommGroup G] [Fintype G] [DecidableEq G]

theorem exists_palette_core_labelling {C : Type*} [Fintype C] (T : SimpleGraph V) [DecidableRel T.Adj]
    (hT : T.IsAcyclic) (parent : V → Option V) (depth : V → ℕ)
    (hOrientation : ∀ u v, T.Adj u v → parent u = some v ∨ parent v = some u)
    (hDepth : ∀ u v, parent u = some v → depth v < depth u)
    (sites marked : Finset V) (hMarked : marked ⊆ sites)
    (hClosed : ∀ v ∉ marked, (markedChildren parent marked v).card ≤ 1)
    {B : ℕ} (group : (Fin B × Fin 4) ↪ marked)
    (hGroupDeg : ∀ s, (T.induce (marked : Set V)).degree (group s) ≤ 8)
    (hGroupInd : ∀ i j, ¬ T.Adj (group i).val (group j).val)
    (step : Fin B → G) (probe : C → Finset G)
    (hBudget : 2 * (36 * sites.card + 1040) ≤ Fintype.card G)
    {w : ℝ} (hw : 0 < w) (hLog : 1 ≤ Real.log w) (b : C → ℝ)
    (hFail : ∑ c, Real.exp (-b c) < 1) :
    ∃ label : V → G, RainbowOn T sites label ∧
      (∀ i, (label (group (i, 1)).val - label (group (i, 0)).val) +
        (label (group (i, 3)).val - label (group (i, 2)).val) = step i) ∧
      ∀ c, (((sites.image label ∩ probe c).card : ℝ) +
        ((batchOldColours T sites label ∩ probe c).card : ℝ)) <
          w * (18 * sites.card * (probe c).card / Fintype.card G) + b c * 36 / Real.log w := by
  classical
  obtain ⟨k, batch, slot, stage, hSites, hPrior, hDisj, hInd, hEdges, hGroups⟩ :=
    exists_palette_core_schedule T parent depth hOrientation hDepth sites marked hMarked hClosed group hGroupDeg hGroupInd
  let displacement (j : ℕ) : G := if h : ∃ i : Fin B, (stage i).val = j then step h.choose else 0
  have hAt (i : Fin B) : displacement (stage i).val = step i := by
    have h : ∃ t : Fin B, (stage t).val = (stage i).val := ⟨i, rfl⟩
    simp only [displacement, dite_eq_left h, stage.injective (Fin.ext h.choose_spec)]
  have hBatch (j : ℕ) : (batch j).card ≤ 4 := by
    simpa only [Fintype.card_coe, Fintype.card_fin] using Fintype.card_le_of_injective (slot j) (slot j).injective
  have hRejection (j : ℕ) (_ : j < k) (label : V → G) :=
    palette_batch_budget T hT (stageVertices ∅ batch j) (batch j) label (card_le_card (hPrior j))
      ((hEdges j).trans (Nat.mul_le_mul_right 8 (hBatch j))) hBudget
  obtain ⟨path, hLab, hProbe⟩ := exists_palette_labelling_with_probes T (fun _ => 0) batch slot displacement k
    hDisj hInd hRejection hEdges probe (by norm_num : (0 : ℝ) < 36) hw hLog
    (fun j => by
      have hj : ((batch j).card : ℝ) ≤ 4 := by exact_mod_cast hBatch j
      norm_num
      linarith) b hFail
  let label := paletteScheduleLabel (fun _ => 0) batch slot displacement k path
  refine ⟨label, hSites ▸ hLab, fun i => ?_, ?_⟩
  · have hCoord (s : Fin 4) : label (group (i, s)).val = quartet (step i) (path (stage i)) s := by
      obtain ⟨hMem, hSlot⟩ := hGroups i s
      have he := paletteScheduleLabel_at_batch (fun _ => (0 : G)) ∅ batch slot displacement
        (fun j _ => hDisj j) path (stage i).isLt ⟨(group (i, s)).val, hMem⟩
      change label (group (i, s)).val =
        quartet (displacement (stage i).val) (path (stage i)) (slot (stage i).val ⟨(group (i, s)).val, hMem⟩) at he
      rw [hAt i, hSlot] at he
      exact he
    simp only [hCoord]
    exact quartet_displacement (step i) (path (stage i))
  · simpa only [hSites, Nat.reduceAdd, Nat.cast_ofNat, show (2 : ℝ) * 9 = 18 by norm_num] using hProbe

theorem exists_palette_digit_labelling {C : Type*} [Fintype C] (T : SimpleGraph V) [DecidableRel T.Adj]
    (hT : T.IsAcyclic) (parent : V → Option V) (depth : V → ℕ)
    (hOrientation : ∀ u v, T.Adj u v → parent u = some v ∨ parent v = some u)
    (hDepth : ∀ u v, parent u = some v → depth v < depth u)
    (sites marked : Finset V) (hMarked : marked ⊆ sites)
    (hClosed : ∀ v ∉ marked, (markedChildren parent marked v).card ≤ 1)
    {D M : ℕ} (group : (Fin D × Fin M × Fin 4) ↪ marked)
    (hGroupDeg : ∀ s, (T.induce (marked : Set V)).degree (group s) ≤ 8)
    (hGroupInd : ∀ i j, ¬ T.Adj (group i).val (group j).val)
    (step : Fin D → G) (probe : C → Finset G)
    (hBudget : 2 * (36 * sites.card + 1040) ≤ Fintype.card G)
    {w : ℝ} (hw : 0 < w) (hLog : 1 ≤ Real.log w) (b : C → ℝ)
    (hFail : ∑ c, Real.exp (-b c) < 1) :
    ∃ label : V → G, RainbowOn T sites label ∧
      (∀ j m, (label (group (j, m, 1)).val - label (group (j, m, 0)).val) +
        (label (group (j, m, 3)).val - label (group (j, m, 2)).val) = step j) ∧
      ∀ c, (((sites.image label ∩ probe c).card : ℝ) +
        ((batchOldColours T sites label ∩ probe c).card : ℝ)) <
          w * (18 * sites.card * (probe c).card / Fintype.card G) + b c * 36 / Real.log w := by
  let e := Fintype.equivFin (Fin D × Fin M)
  let group' := (((e.symm.prodCongr (Equiv.refl (Fin 4))).trans (Equiv.prodAssoc ..)).toEmbedding).trans group
  let step' x := step (e.symm x).1
  obtain ⟨label, hLab, hStep, hProbe⟩ := exists_palette_core_labelling T hT parent depth hOrientation hDepth sites
    marked hMarked hClosed group' (fun x => hGroupDeg _) (fun x y => hGroupInd _ _) step' probe hBudget hw hLog b hFail
  refine ⟨label, hLab, fun j m => ?_, hProbe⟩
  have h := hStep (e (j, m))
  simpa [group', step', Equiv.prodAssoc] using h

end HarmoniousTrees.Compact
