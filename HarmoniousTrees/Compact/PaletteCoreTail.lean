module

public import HarmoniousTrees.Compact.PaletteCoreProbeBound
public import HarmoniousTrees.Compact.PaletteCombinedHistory
public import HarmoniousTrees.Compact.PaletteJointTail
public import HarmoniousTrees.Compact.PaletteFilteredSchedule

@[expose] public section

/-! Joint choice of the core labels, the quartet increments and the directed incidence bounds. -/

namespace HarmoniousTrees.Compact

open Finset DenseExact RankedAffine

variable {V I : Type*} [Fintype V] [DecidableEq V] [Fintype I] [DecidableEq I]
variable {n D : ℕ} [NeZero n]

structure PaletteCoreEstimates (T : SimpleGraph V) [DecidableRel T.Adj] (sites : Finset V)
    (f : V → ZMod n) (parent : I → V) (μ : I → ℝ) (r B : ℕ)
    (step : Fin D → ZMod n) (slope : ZMod n) (w M : ℝ) : Prop where
  rainbow : RainbowOn T sites f
  occupancy : ∀ c, let P := paletteProbeSet r step slope c
    ((sites.image f ∩ P).card : ℝ) + ((batchOldColours T sites f ∩ P).card : ℝ) ≤
      paletteCoreProbeBound n sites.card P.card w
  row : ∀ j x (R : Finset (ZMod n)), sites.image f ⊆ R →
    (∑ y ∈ shiftSegment r x (step j), if y ∈ R then 0 else
      shiftAverage (f ∘ parent) μ (fun z => if z ∈ batchOldColours T sites f then 1 else 0) y) ≤
        paletteCoreSegmentBound n sites.card r B w M
  column : ∀ j x,
    (∑ y ∈ shiftSegment r x (step j), shiftAverage (fun i => -f (parent i)) μ
      (fun z => if z ∈ sites.image f then 1 else 0) y) ≤ paletteCoreSegmentBound n sites.card r B w M

set_option maxHeartbeats 1200000 in
theorem exists_palette_core_history (T : SimpleGraph V) [DecidableRel T.Adj] (hT : T.IsAcyclic)
    (initial : V → ZMod n) (batch : ℕ → Finset V) (slot : ∀ j, batch j ↪ Fin 4) (d : ℕ → ZMod n)
    (k : ℕ) (hDisj : ∀ j, Disjoint (stageVertices ∅ batch j) (batch j))
    (hInd : ∀ j, ∀ u ∈ batch j, ∀ v ∈ batch j, ¬ T.Adj u v)
    (hEdges : ∀ j, Fintype.card (BatchEdges T (stageVertices ∅ batch j) (batch j)) ≤ (batch j).card * 8)
    (hBudget : ∀ j < k, ∀ label : V → ZMod n,
      let old := stageVertices ∅ batch j
      let E := BatchEdges T old (batch j)
      2 * (4 * (old.image label).card + Fintype.card E * (batchOldColours T old label).card +
        16 + (Fintype.card E) ^ 2) ≤ Fintype.card (ZMod n))
    (bad : Finset (ZMod n)) (hBad : 8 * bad.card ≤ n)
    (parent : I ↪ V) (hParent : ∀ i, parent i ∈ stageVertices ∅ batch k)
    (μ : I → ℝ) (hμ : ∀ i, 0 ≤ μ i) (hTotal : ∑ i, μ i = 1)
    (r B : ℕ) (step : Fin D → ZMod n) (slope : ZMod n)
    {w M : ℝ} (hw : 0 < w) (hLog : 1 ≤ Real.log w) (hM : 0 < M) (hUpper : ∀ i, μ i ≤ M)
    (hFail : D + 1 + D < n ^ 2) (hB : 1 ≤ B)
    (hSmall : paletteCoreProbeBound n (stageVertices ∅ batch k).card ((r + 1) ^ 2) w ≤ B) :
    ∃ history : Fin k → ZMod n × ZMod n × ZMod n,
      PaletteCoreEstimates T (stageVertices ∅ batch k) (paletteScheduleLabel initial batch slot d k history)
        parent μ r B step slope w M ∧
      ∀ i : Fin k, quartet (d i) (history i) 1 - quartet (d i) (history i) 0 ∉ bad ∧
        quartet (d i) (history i) 3 - quartet (d i) (history i) 2 ∉ bad := by
  classical
  have hEmpty : RainbowOn T (∅ : Finset V) initial := by simp [RainbowOn, Set.InjOn]
  obtain ⟨next,hDom,hLegal⟩ := exists_palette_schedule_with_good_increments T initial ∅ hEmpty batch slot d k
    (fun j _ => hDisj j) (fun j _ => hInd j) hBudget bad hBad
  let old := stageVertices ∅ batch
  let label := paletteScheduleLabel initial batch slot d
  let P := paletteProbeSet r step slope
  let S (b : Fin D × ZMod n) := shiftSegment r b.2 (step b.1)
  let pre (c : PaletteProbe n D) (j : ℕ) (h : Fin j → ZMod n × ZMod n × ZMod n) :=
    quartetOccupancy (d j) (batchCoordinate T (old j) (batch j) (slot j))
      (batchOffset T (old j) (batch j) (label j h)) (P c)
  let pair (b : Fin D × ZMod n) (j : ℕ) (h : Fin j → ZMod n × ZMod n × ZMod n)
      (p : ZMod n × ZMod n × ZMod n) := paletteJointIncrement T (old j) (batch j) parent μ (S b)
        (extendQuartet (batch j) (slot j) (label j h) (d j) p)
  let a (c : PaletteProbe n D) (j : ℕ) := 36 * ((batch j).card : ℝ) * (P c).card / n
  let m (b : Fin D × ZMod n) (j : ℕ) :=
    4 * (2 * ((S b).card : ℝ) / n) * paletteJointMass T (old j) (batch j) parent μ
  let th (c : PaletteProbe n D) := w * (∑ j ∈ range k, a c j) + 4 * Real.log n * 36 / Real.log w
  have hTh (c) : th c = paletteCoreProbeBound n (old k).card (P c).card w :=
    palette_core_probe_sum batch hDisj k _ w
  have hCard (j) : (Fintype.card (BatchObservation T (old j) (batch j)) : ℝ) ≤
      9 * ((batch j).card : ℝ) := by
    exact_mod_cast batch_observations_card T (old j) (batch j) (hEdges j)
  have hRange (c j h p) : 0 ≤ pre c j h p ∧ pre c j h p ≤ 36 := by
    have hN : (batch j).card ≤ 4 := by simpa using Fintype.card_le_of_injective (slot j) (slot j).injective
    have hC : ((batch j).card : ℝ) ≤ 4 := by exact_mod_cast hN
    unfold pre
    refine ⟨(quartetOccupancy_range ..).1, (quartetOccupancy_range ..).2.trans ((hCard j).trans ?_)⟩
    linarith only [hC]
  have hMean (c j h) : (next j h).expect (pre c j h) ≤ a c j := by
    unfold pre a
    refine (quartetOccupancy_mean_factor_le _ _ _ _ _ 4 (hDom j h)).trans ?_
    rw [ZMod.card]
    apply div_le_div_of_nonneg_right _ (Nat.cast_nonneg _)
    apply mul_le_mul_of_nonneg_right _ (Nat.cast_nonneg _)
    linarith only [hCard j]
  have hMn (b j) : 0 ≤ m b j :=
    mul_nonneg (by positivity) (paletteJointMass_nonnegative T (old j) (batch j) parent μ hμ)
  have hBpos : 0 < B := hB
  have hTail := exists_history_with_guarded_palette_bounds next pre pair a m (fun _ => 36)
    (fun _ => 328 * B * M) (fun _ => by norm_num) (fun _ => by positivity)
    (fun _ => 4 * Real.log n) (fun _ => 4 * Real.log n) k hw hLog
    (palette_joint_failure_lt_one hFail) hRange hMean (fun _ _ => by unfold a; positivity) hMn
  have hOcc (j) (h : Fin j → ZMod n × ZMod n × ZMod n)
      (hPre : ∀ c, historyScore (pre c) j h ≤ th c) (c : PaletteProbe n D) :
      (((old j).image (label j h) ∩ P c).card : ℝ) +
        ((batchOldColours T (old j) (label j h) ∩ P c).card : ℝ) ≤
          paletteCoreProbeBound n (old k).card (P c).card w :=
    (paletteSchedule_occupation_le_history T initial batch slot d (P c) j (fun l _ => hDisj l)
      (fun l _ => hInd l) h).trans ((hPre c).trans_eq (hTh c))
  have hGuard (b : Fin D × ZMod n) j h p
      (hg : j < k ∧ supportedHistory next j h ∧ ∀ c, historyScore (pre c) j h ≤ th c) :
      0 ≤ pair b j h p ∧ pair b j h p ≤ 328 * B * M := by
    have hBoth (x : ZMod n) :
        (((old j).image (label j h) ∩ shiftSegment r x (step b.1)).card : ℝ) +
        ((batchOldColours T (old j) (label j h) ∩ shiftSegment r x (step b.1)).card : ℝ) ≤ B := by
      have hh := hOcc j h hg.2.2 (.inl (b.1, 0, x))
      simp only [P, paletteProbeSet, paletteDifferenceProbe_zero] at hh
      exact hh.trans (palette_core_probe_small hw.le hSmall
        ((shiftSegment_card_le r x (step b.1)).trans (by nlinarith)))
    exact paletteJointIncrement_range T (old j) (batch j) (hDisj j) (slot j) (label j h)
      (hLegal j hg.1.le h hg.2.1).1 (d j) p r b.2 (step b.1) parent μ hM.le hB hμ hUpper (hEdges j)
      (fun x => Nat.cast_le.mp ((le_add_of_nonneg_right (Nat.cast_nonneg _)).trans (hBoth x)))
      (fun x => Nat.cast_le.mp ((le_add_of_nonneg_left (Nat.cast_nonneg _)).trans (hBoth x)))
  obtain ⟨hist, hHist, hPre, hPairs⟩ := hTail hGuard (fun b j h _ =>
    paletteJointIncrement_mean_le T (old j) (batch j) (hDisj j) (slot j) (label j h)
      (d j) parent (S b) μ hμ (next j h) (hDom j h))
  obtain ⟨hRainbow, hIncs⟩ := hLegal k le_rfl hist hHist
  have hSum := sum_paletteJointMass_le T hT batch k parent μ hμ hTotal hDisj hInd (label k hist) hRainbow
  have hBound (b) : historyScore (pair b) k hist ≤ paletteCoreSegmentBound n (old k).card r B w M := by
    refine (hPairs b).le.trans ?_
    unfold m paletteCoreSegmentBound
    rw [← mul_sum]
    have hS : ((S b).card : ℝ) ≤ (r : ℝ) + 1 := by exact_mod_cast shiftSegment_card_le r b.2 (step b.1)
    have hPos : 0 ≤ ∑ j ∈ range k, paletteJointMass T (old j) (batch j) parent μ :=
      sum_nonneg fun _ _ => paletteJointMass_nonnegative _ _ _ _ μ hμ
    gcongr
  have hBoth (b) := palette_joint_core_history T initial batch slot d parent μ hμ (S b)
    hDisj hInd k hist hParent
  exact ⟨hist, ⟨hRainbow, hOcc k hist (fun c => (hPre c).le),
    fun j x R hR => ((hBoth (j,x)).1 R hR).trans (hBound (j,x)),
    fun j x => (hBoth (j,x)).2.trans (hBound (j,x))⟩, hIncs⟩

end HarmoniousTrees.Compact
