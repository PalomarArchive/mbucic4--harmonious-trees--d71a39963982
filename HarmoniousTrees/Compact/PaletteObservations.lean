module

public import HarmoniousTrees.Compact.PaletteSchedule

@[expose] public section

/-! Translating adaptive palette occupancy into counts on the actual partial tree. -/

namespace HarmoniousTrees.Compact

open Finset DenseExact RankedAffine

variable {V G : Type*} [DecidableEq V] [AddCommGroup G] [Fintype G] [DecidableEq G]

abbrev BatchObservation (T : SimpleGraph V) (old new : Finset V) :=
  new ⊕ BatchEdges T old new

def batchCoordinate (T : SimpleGraph V) (old new : Finset V) (slot : new ↪ Fin 4) :
    BatchObservation T old new → Fin 4
  | .inl v => slot v
  | .inr e => slot e.val.1

def batchOffset (T : SimpleGraph V) (old new : Finset V) (label : V → G) :
    BatchObservation T old new → G
  | .inl _ => 0
  | .inr e => label e.val.2.val

omit [DecidableEq V] in
theorem batch_observations_card (T : SimpleGraph V) [DecidableRel T.Adj] (old new : Finset V)
    {E : ℕ} (hEdges : Fintype.card (BatchEdges T old new) ≤ new.card * E) :
    Fintype.card (BatchObservation T old new) ≤ (E + 1) * new.card := by
  rw [Fintype.card_sum, Fintype.card_coe, Nat.add_mul, one_mul, Nat.mul_comm E]
  omega

theorem sum_stage_card (batch : ℕ → Finset V) (k : ℕ)
    (hDisj : ∀ j < k, Disjoint (stageVertices ∅ batch j) (batch j)) :
    ∑ j ∈ range k, (batch j).card = (stageVertices ∅ batch k).card := by
  induction k with
  | zero => simp [stageVertices]
  | succ k ih =>
    rw [sum_range_succ, ih (fun j hj => hDisj j (Nat.lt_succ_of_lt hj)), stageVertices,
      card_union_of_disjoint (hDisj k (Nat.lt_succ_self k))]

omit [Fintype G] in
/-- A proposal contributes one test for each new vertex and one for each
edge crossing from the new batch to the previous sites. -/
theorem batch_occupation_increment (T : SimpleGraph V) [DecidableRel T.Adj]
    (old new : Finset V) (hDisj : Disjoint old new)
    (hInd : ∀ u ∈ new, ∀ v ∈ new, ¬ T.Adj u v) (slot : new ↪ Fin 4)
    (label : V → G) (d : G) (p : G × G × G) (probe : Finset G) :
    let after := extendQuartet new slot label d p
    (((old ∪ new).image after ∩ probe).card : ℝ) +
        ((batchOldColours T (old ∪ new) after ∩ probe).card : ℝ) ≤
      ((old.image label ∩ probe).card : ℝ) + ((batchOldColours T old label ∩ probe).card : ℝ) +
        quartetOccupancy d (batchCoordinate T old new slot) (batchOffset T old new label) probe p := by
  classical
  dsimp only
  let after := extendQuartet new slot label d p
  let readout (x : BatchObservation T old new) := quartet d p (batchCoordinate T old new slot x) +
    batchOffset T old new label x
  let vertex (x : new) := readout (.inl x)
  let colour (e : BatchEdges T old new) := readout (.inr e)
  have hOld {x : V} (hx : x ∈ old) : after x = label x := by
    exact dite_eq_right (fun h => disjoint_left.mp hDisj hx h)
  have hNew {x : V} (hx : x ∈ new) : after x = vertex ⟨x, hx⟩ := by
    change extendQuartet new slot label d p x = quartet d p (slot ⟨x, hx⟩) + 0
    rw [extendQuartet, dite_eq_left hx, add_zero]
  have hCross (e : BatchEdges T old new) : after e.val.1.val + after e.val.2.val = colour e := by
    rw [hNew e.val.1.property, hOld e.val.2.property]
    change quartet d p (slot e.val.1) + 0 + label e.val.2.val = _
    rw [add_zero]
    rfl
  let vHits := (univ : Finset new).filter (fun v => vertex v ∈ probe)
  let eHits := (univ : Finset (BatchEdges T old new)).filter (fun e => colour e ∈ probe)
  have hRows : (old ∪ new).image after ∩ probe ⊆ (old.image label ∩ probe) ∪ vHits.image vertex := by
    intro x hx
    obtain ⟨ha, ht⟩ := mem_inter.mp hx
    obtain ⟨v, hv, rfl⟩ := mem_image.mp ha
    rcases mem_union.mp hv with hv | hv
    · rw [hOld hv] at ht ⊢
      exact mem_union_left _ (mem_inter.mpr ⟨mem_image.mpr ⟨v, hv, rfl⟩, ht⟩)
    · rw [hNew hv] at ht ⊢
      exact mem_union_right _ (mem_image.mpr ⟨⟨v, hv⟩, mem_filter.mpr ⟨mem_univ _, ht⟩, rfl⟩)
  have hColours : batchOldColours T (old ∪ new) after ∩ probe ⊆
      (batchOldColours T old label ∩ probe) ∪ eHits.image colour := by
    intro x hx
    obtain ⟨ha, ht⟩ := mem_inter.mp hx
    obtain ⟨⟨v, w⟩, hPair, rfl⟩ := mem_image.mp ha
    obtain ⟨hMem, hAdj⟩ := mem_filter.mp hPair
    obtain ⟨hv, hw⟩ := mem_product.mp hMem
    change T.Adj v w at hAdj
    rcases mem_union.mp hv with hv | hv <;> rcases mem_union.mp hw with hw | hw
    · rw [hOld hv, hOld hw] at ht ⊢
      exact mem_union_left _ (mem_inter.mpr ⟨mem_image.mpr ⟨(v, w),
        mem_filter.mpr ⟨mem_product.mpr ⟨hv, hw⟩, hAdj⟩, rfl⟩, ht⟩)
    · let e : BatchEdges T old new := ⟨(⟨w, hw⟩, ⟨v, hv⟩), hAdj.symm⟩
      have he : after v + after w = colour e := (add_comm ..).trans (hCross e)
      rw [he] at ht ⊢
      exact mem_union_right _ (mem_image.mpr ⟨e, mem_filter.mpr ⟨mem_univ _, ht⟩, rfl⟩)
    · let e : BatchEdges T old new := ⟨(⟨v, hv⟩, ⟨w, hw⟩), hAdj⟩
      rw [show after v + after w = colour e from hCross e] at ht ⊢
      exact mem_union_right _ (mem_image.mpr ⟨e, mem_filter.mpr ⟨mem_univ _, ht⟩, rfl⟩)
    · exact (hInd v hv w hw hAdj).elim
  have hV := (card_le_card hRows).trans ((card_union_le _ _).trans (Nat.add_le_add_left card_image_le _))
  have hE := (card_le_card hColours).trans ((card_union_le _ _).trans (Nat.add_le_add_left card_image_le _))
  have hScore : quartetOccupancy d (batchCoordinate T old new slot) (batchOffset T old new label) probe p =
      (vHits.card : ℝ) + (eHits.card : ℝ) := by
    unfold quartetOccupancy
    rw [Fintype.sum_sum_type]
    calc
      _ = (∑ v : new, if vertex v ∈ probe then (1 : ℝ) else 0) +
          (∑ e : BatchEdges T old new, if colour e ∈ probe then (1 : ℝ) else 0) := by
        congr 1 <;> apply sum_congr rfl
        · intro v _
          have he : quartet d p (batchCoordinate T old new slot (.inl v)) +
              batchOffset T old new label (.inl v) = vertex v := rfl
          by_cases hv : vertex v ∈ probe <;> simp only [he, hv, ite_true, ite_false]
        · intro e _
          have he : quartet d p (batchCoordinate T old new slot (.inr e)) +
              batchOffset T old new label (.inr e) = colour e := rfl
          by_cases hv : colour e ∈ probe <;> simp only [he, hv, ite_true, ite_false]
      _ = _ := by simp only [vHits, eHits, ← sum_filter, sum_const, nsmul_eq_mul, mul_one]
  rw [hScore]
  have hv : (((old ∪ new).image after ∩ probe).card : ℝ) ≤
      ((old.image label ∩ probe).card : ℝ) + vHits.card := by exact_mod_cast hV
  have he : ((batchOldColours T (old ∪ new) after ∩ probe).card : ℝ) ≤
      ((batchOldColours T old label ∩ probe).card : ℝ) + eHits.card := by exact_mod_cast hE
  linarith

theorem paletteSchedule_occupation_le_history (T : SimpleGraph V) [DecidableRel T.Adj]
    (initial : V → G) (batch : ℕ → Finset V) (slot : ∀ j, batch j ↪ Fin 4)
    (displacement : ℕ → G) (probe : Finset G) (k : ℕ)
    (hDisj : ∀ j < k, Disjoint (stageVertices ∅ batch j) (batch j))
    (hInd : ∀ j < k, ∀ u ∈ batch j, ∀ v ∈ batch j, ¬ T.Adj u v)
    (path : Fin k → G × G × G) :
    let old := stageVertices ∅ batch
    let label := paletteScheduleLabel initial batch slot displacement
    (((old k).image (label k path) ∩ probe).card : ℝ) +
        ((batchOldColours T (old k) (label k path) ∩ probe).card : ℝ) ≤
      historyScore (fun j history => quartetOccupancy (displacement j)
        (batchCoordinate T (old j) (batch j) (slot j))
        (batchOffset T (old j) (batch j) (label j history)) probe) k path := by
  induction k with
  | zero => simp [historyScore, stageVertices, batchOldColours]
  | succ k ih =>
    let old := stageVertices ∅ batch
    let label := paletteScheduleLabel initial batch slot displacement
    have hLast := Nat.lt_succ_self k
    have hStep := batch_occupation_increment T (old k) (batch k) (hDisj k hLast) (hInd k hLast)
      (slot k) (label k (Fin.init path)) (displacement k) (path (Fin.last k)) probe
    have hEarlier := ih (fun j hj => hDisj j (Nat.lt_succ_of_lt hj))
      (fun j hj => hInd j (Nat.lt_succ_of_lt hj)) (Fin.init path)
    exact hStep.trans (add_le_add hEarlier le_rfl)

theorem exists_palette_labelling_with_probes {C : Type*} [Fintype C] (T : SimpleGraph V) [DecidableRel T.Adj]
    (initial : V → G) (batch : ℕ → Finset V) (slot : ∀ j, batch j ↪ Fin 4)
    (displacement : ℕ → G) (k : ℕ)
    (hDisj : ∀ j, Disjoint (stageVertices ∅ batch j) (batch j))
    (hInd : ∀ j, ∀ u ∈ batch j, ∀ v ∈ batch j, ¬ T.Adj u v)
    (hBudget : ∀ j < k, ∀ label : V → G,
      let old := stageVertices ∅ batch j
      let E := BatchEdges T old (batch j)
      2 * (4 * (old.image label).card + Fintype.card E * (batchOldColours T old label).card +
        16 + (Fintype.card E) ^ 2) ≤ Fintype.card G)
    {E : ℕ} (hEdges : ∀ j, Fintype.card (BatchEdges T (stageVertices ∅ batch j) (batch j)) ≤
      (batch j).card * E) (probe : C → Finset G)
    {H w : ℝ} (hH : 0 < H) (hw : 0 < w) (hLog : 1 ≤ Real.log w)
    (hSize : ∀ j, ((E + 1 : ℕ) : ℝ) * (batch j).card ≤ H) (b : C → ℝ)
    (hFail : ∑ c, Real.exp (-b c) < 1) :
    ∃ path : Fin k → G × G × G,
      let old := stageVertices ∅ batch k
      let label := paletteScheduleLabel initial batch slot displacement k path
      RainbowOn T old label ∧ ∀ c,
        (((old.image label ∩ probe c).card : ℝ) + ((batchOldColours T old label ∩ probe c).card : ℝ)) <
          w * (2 * ((E + 1 : ℕ) : ℝ) * old.card * (probe c).card / Fintype.card G) + b c * H / Real.log w := by
  classical
  have hEmpty : RainbowOn T (∅ : Finset V) initial := by simp [RainbowOn, Set.InjOn]
  obtain ⟨next, hDom, hRainbow⟩ := exists_palette_schedule_law T initial ∅ hEmpty batch slot displacement k
    (fun j _ => hDisj j) (fun j _ => hInd j) hBudget
  let old := stageVertices ∅ batch
  let label := paletteScheduleLabel initial batch slot displacement
  let Obs (j : ℕ) := BatchObservation T (old j) (batch j)
  let _ (j : ℕ) : Fintype (Obs j) := inferInstanceAs (Fintype (BatchObservation T (old j) (batch j)))
  have hCard (j : ℕ) : (Fintype.card (Obs j) : ℝ) ≤ ((E + 1 : ℕ) : ℝ) * (batch j).card := by
    exact_mod_cast batch_observations_card T (old j) (batch j) (hEdges j)
  obtain ⟨path, hPath, hCount⟩ := exists_palette_exposure_with_probes next hDom Obs
    (fun j => batchCoordinate T (old j) (batch j) (slot j))
    (fun j history => batchOffset T (old j) (batch j) (label j history)) displacement probe
    hH hw hLog (fun j => (hCard j).trans (hSize j)) k b hFail
  refine ⟨path, hRainbow k le_rfl path hPath, fun c => ?_⟩
  apply ((paletteSchedule_occupation_le_history T initial batch slot displacement (probe c) k
    (fun j _ => hDisj j) (fun j _ => hInd j) path).trans_lt (hCount c)).trans_le
  gcongr
  calc
    _ ≤ ∑ j ∈ range k, 2 * (((E + 1 : ℕ) : ℝ) * (batch j).card) * (probe c).card / Fintype.card G := by
      exact sum_le_sum (fun j _ => by gcongr; exact hCard j)
    _ = _ := by
      have hs : (∑ j ∈ range k, ((batch j).card : ℝ)) = ((old k).card : ℝ) := by
        exact_mod_cast sum_stage_card batch k (fun j _ => hDisj j)
      rw [← hs]
      simp only [mul_sum, sum_mul, sum_div]
      apply sum_congr rfl
      intro j _
      ring

end HarmoniousTrees.Compact
