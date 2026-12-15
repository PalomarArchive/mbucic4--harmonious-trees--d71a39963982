module

public import HarmoniousTrees.Compact.PaletteCoreTail

@[expose] public section

/-! The digit identities and both safe increments hold on the same core as all probe estimates. -/

namespace HarmoniousTrees.Compact

open Finset DenseExact RankedAffine

variable {V : Type*} [Fintype V] [DecidableEq V] {n D m : ℕ} [NeZero n]

def PaletteQuartetCondition (values : Fin 4 → ZMod n) (d : ZMod n) (bad : Finset (ZMod n)) : Prop :=
  (values 1 - values 0) + (values 3 - values 2) = d ∧
    values 1 - values 0 ∉ bad ∧ values 3 - values 2 ∉ bad

set_option maxHeartbeats 650000 in
theorem exists_palette_core_joint_label (T : SimpleGraph V) [DecidableRel T.Adj]
    (hT : T.IsAcyclic) (parent : V → Option V) (depth : V → ℕ)
    (hOrientation : ∀ u v, T.Adj u v → parent u = some v ∨ parent v = some u)
    (hDepth : ∀ u v, parent u = some v → depth v < depth u)
    (marked : Finset V)
    (hClosed : ∀ v ∉ marked, (markedChildren parent marked v).card ≤ 1)
    (group : (Fin D × Fin m × Fin 4) ↪ marked)
    (hGroupDeg : ∀ s, (T.induce (marked : Set V)).degree (group s) ≤ 8)
    (hGroupInd : ∀ i j, ¬ T.Adj (group i).val (group j).val)
    (hBudget : 2 * (36 * (univ : Finset V).card + 1040) ≤ Fintype.card (ZMod n))
    (bad : Finset (ZMod n)) (hBad : 8 * bad.card ≤ n)
    (μ : Fin D × Fin m × Fin 4 → ℝ) (hμ : ∀ i, 0 ≤ μ i) (hTotal : ∑ i, μ i = 1)
    (r B : ℕ) (step : Fin D → ZMod n) (slope : ZMod n)
    {w M : ℝ} (hw : 0 < w) (hLog : 1 ≤ Real.log w) (hM : 0 < M) (hUpper : ∀ i, μ i ≤ M)
    (hFail : D + 1 + D < n ^ 2) (hB : 1 ≤ B)
    (hSmall : paletteCoreProbeBound n (univ : Finset V).card ((r + 1) ^ 2) w ≤ B) :
    ∃ label : V → ZMod n, PaletteCoreEstimates T univ label (fun i => (group i).val) μ r B step slope w M ∧
      ∀ j l, PaletteQuartetCondition (fun s => label (group (j,l,s)).val) (step j) bad := by
  classical
  let e := Fintype.equivFin (Fin D × Fin m)
  let grouped := (((e.symm.prodCongr (Equiv.refl (Fin 4))).trans (Equiv.prodAssoc ..)).toEmbedding).trans group
  let step' x := step (e.symm x).1
  obtain ⟨k, batch, slot, stage, hSites, hPrior, hDisj, hInd, hEdges, hGroups⟩ :=
    exists_palette_core_schedule T parent depth hOrientation hDepth univ marked (subset_univ _) hClosed grouped
      (fun x => hGroupDeg _) (fun x y => hGroupInd _ _)
  let A := Fin (Fintype.card (Fin D × Fin m))
  let d (j : ℕ) : ZMod n := if h : ∃ i : A, (stage i).val = j then step' h.choose else 0
  have hAt (i : A) : d (stage i).val = step' i := by
    have h : ∃ t : A, (stage t).val = (stage i).val := ⟨i, rfl⟩
    simp only [d, dite_eq_left h, stage.injective (Fin.ext h.choose_spec)]
  have hBatch (j : ℕ) : (batch j).card ≤ 4 := by
    simpa only [Fintype.card_coe, Fintype.card_fin] using Fintype.card_le_of_injective (slot j) (slot j).injective
  have hRejection (j : ℕ) (_ : j < k) (label : V → ZMod n) :=
    palette_batch_budget T hT (stageVertices ∅ batch j) (batch j) label (card_le_card (hPrior j))
      ((hEdges j).trans (Nat.mul_le_mul_right 8 (hBatch j))) hBudget
  let index := group.trans (Function.Embedding.subtype fun z : V => z ∈ marked)
  obtain ⟨path, hCore, hGood⟩ := exists_palette_core_history T hT (fun _ => 0) batch slot d k hDisj hInd
    hEdges hRejection bad hBad index (by rw [hSites]; exact fun _ => mem_univ _)
    μ hμ hTotal r B step slope hw hLog hM hUpper hFail hB (by rwa [hSites])
  let label := paletteScheduleLabel (fun _ => 0) batch slot d k path
  rw [hSites] at hCore
  refine ⟨label, hCore, fun j l => ?_⟩
  have hCond (i : A) : PaletteQuartetCondition (fun s => label (grouped (i,s)).val) (step' i) bad := by
    have hCoord (s : Fin 4) : label (grouped (i, s)).val = quartet (step' i) (path (stage i)) s := by
      obtain ⟨hMem, hSlot⟩ := hGroups i s
      have he := paletteScheduleLabel_at_batch (fun _ => (0 : ZMod n)) ∅ batch slot d
        (fun j _ => hDisj j) path (stage i).isLt ⟨(grouped (i, s)).val, hMem⟩
      change label (grouped (i, s)).val =
        quartet (d (stage i).val) (path (stage i)) (slot (stage i).val ⟨(grouped (i, s)).val, hMem⟩) at he
      rw [hAt i, hSlot] at he
      exact he
    have hh := hGood (stage i)
    rw [hAt] at hh
    simp only [PaletteQuartetCondition, hCoord]
    exact ⟨quartet_displacement (step' i) (path (stage i)), hh⟩
  simpa [grouped, step', Equiv.prodAssoc] using hCond (e (j,l))

end HarmoniousTrees.Compact
