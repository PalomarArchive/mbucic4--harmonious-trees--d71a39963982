module

public import HarmoniousTrees.CycleTrades
public import Mathlib.Tactic

@[expose] public section

open Finset
open scoped BigOperators

namespace HarmoniousTrees.TradePlacement

noncomputable section

variable {G J : Type*} [AddCommGroup G] [Fintype G] [DecidableEq G] [Fintype J]

def translated (s : Finset G) (z : G) : Finset G := s.image (fun x => x + z)

omit [Fintype G] in
@[simp] theorem card_translated (s : Finset G) (z : G) : (translated s z).card = s.card :=
  card_image_of_injective s (add_left_injective z)

def thickened (s band : Finset G) : Finset G :=
  (s ×ˢ band).image (fun xy => xy.1 + xy.2)

omit [Fintype G] in
theorem card_thickened_le (s band : Finset G) : (thickened s band).card ≤ s.card * band.card :=
  card_image_le.trans_eq (card_product s band)

def badShifts (shape blocked : Finset G) : Finset G :=
  (blocked ×ˢ shape).image (fun xy => xy.1 - xy.2)

omit [Fintype G] in
theorem card_badShifts_le (shape blocked : Finset G) :
    (badShifts shape blocked).card ≤ shape.card * blocked.card := by
  exact card_image_le.trans_eq ((card_product blocked shape).trans (Nat.mul_comm _ _))

omit [Fintype G] in
theorem disjoint_of_not_bad (shape blocked : Finset G) {z : G}
    (h : z ∉ badShifts shape blocked) : Disjoint (translated shape z) blocked := by
  rw [Finset.disjoint_left]
  intro x hx hb
  obtain ⟨y, hy, rfl⟩ := mem_image.1 hx
  exact h (mem_image.2 ⟨(y + z, y), mem_product.2 ⟨hb, hy⟩, by
    change y + z - y = z
    abel⟩)

def goodShifts (shape blocked : J → Finset G) : Finset G :=
  univ \ univ.biUnion (fun j => badShifts (shape j) (blocked j))

theorem goodShifts_disjoint (shape blocked : J → Finset G) {z : G}
    (hz : z ∈ goodShifts shape blocked) (j : J) :
    Disjoint (translated (shape j) z) (blocked j) :=
  disjoint_of_not_bad _ _ (fun h => (mem_sdiff.1 hz).2 (mem_biUnion.2 ⟨j, mem_univ j, h⟩))

theorem goodShifts_card_add_bound (shape blocked : J → Finset G) :
    Fintype.card G ≤ (goodShifts shape blocked).card + ∑ j, (shape j).card * (blocked j).card := by
  let bad := univ.biUnion (fun j => badShifts (shape j) (blocked j))
  have hBad : bad.card ≤ ∑ j, (shape j).card * (blocked j).card :=
    card_biUnion_le.trans (sum_le_sum fun j _ => card_badShifts_le _ _)
  change Fintype.card G ≤ (univ \ bad).card + _
  rw [card_sdiff, inter_univ, card_univ]
  have hUniv : bad.card ≤ Fintype.card G := card_le_univ bad
  omega

/-- If the simultaneous exclusions use at most half the ambient cardinality,
the uniform choice of a good shift has point probability at most twice the
uniform probability on the entire group. -/
theorem goodShifts_half (shape blocked : J → Finset G)
    (hHalf : 2 * (∑ j, (shape j).card * (blocked j).card) ≤ Fintype.card G) :
    Fintype.card G ≤ 2 * (goodShifts shape blocked).card := by
  have h := goodShifts_card_add_bound shape blocked
  omega

/-- The uniform law on allowed shifts has the point bound used in the
manuscript's reserve exposure and visit estimates. -/
theorem exists_good_shift_law [Nonempty G] (shape blocked : J → Finset G)
    (hHalf : 2 * (∑ j, (shape j).card * (blocked j).card) ≤ Fintype.card G) :
    ∃ law : G → ℝ, (∑ z, law z) = 1 ∧
      (∀ z, 0 ≤ law z ∧ law z ≤ 2 / (Fintype.card G : ℝ)) ∧
      ∀ z, 0 < law z → ∀ j, Disjoint (translated (shape j) z) (blocked j) := by
  classical
  let good := goodShifts shape blocked
  have hGood : Fintype.card G ≤ 2 * good.card := goodShifts_half shape blocked hHalf
  have hG : 0 < Fintype.card G := Fintype.card_pos
  have hPos : 0 < (good.card : ℝ) := Nat.cast_pos.2 (by omega)
  have hBound : (Fintype.card G : ℝ) ≤ 2 * (good.card : ℝ) := by exact_mod_cast hGood
  let law (z : G) : ℝ := if z ∈ good then (good.card : ℝ)⁻¹ else 0
  refine ⟨law, ?_, fun z => ?_, fun z hz j => ?_⟩
  · unfold law
    rw [← sum_filter]
    have hf : univ.filter (fun z => z ∈ good) = good := by ext; simp
    rw [hf, sum_const, nsmul_eq_mul, mul_inv_cancel₀ hPos.ne']
  · by_cases hz : z ∈ good
    · rw [show law z = (good.card : ℝ)⁻¹ by simp [law, hz]]
      refine ⟨inv_nonneg.2 hPos.le, ?_⟩
      rw [← one_div, div_le_div_iff₀ hPos (Nat.cast_pos.2 hG)]
      simpa only [one_mul] using hBound
    · simp [law, hz]
      positivity
  · apply goodShifts_disjoint shape blocked _ j
    change z ∈ good
    by_contra h
    simp [law, h] at hz

def blockedSites (forbidden band used : J → Finset G) (j : J) : Finset G :=
  forbidden j ∪ thickened (used j) (band j)

def updatedSites (used shape : J → Finset G) (z : G) (j : J) : Finset G :=
  used j ∪ translated (shape j) z

def legalPlacement (forbidden band : J → Finset G) :
    (J → Finset G) → List (J → Finset G) → List G → Prop
  | _, [], [] => True
  | used, shape :: shapes, z :: shifts =>
      z ∈ goodShifts shape (blockedSites forbidden band used) ∧
        legalPlacement forbidden band (updatedSites used shape z) shapes shifts
  | _, _, _ => False

def remainingSize (shapes : List (J → Finset G)) (j : J) : ℕ :=
  (shapes.map (fun shape => (shape j).card)).sum

def packingBudget (forbidden band used : J → Finset G) (maxSize : J → ℕ)
    (shapes : List (J → Finset G)) : ℕ :=
  ∑ j, maxSize j * ((forbidden j).card + (band j).card * ((used j).card + remainingSize shapes j))

/-- All tracks of every reserve shape can be simultaneously translated. Bands
can enforce extra separation between translates, and extra tracks can enforce
separation between large-score sets. -/
theorem greedy_placement (shapes : List (J → Finset G)) (forbidden band used : J → Finset G)
    (maxSize : J → ℕ) (hMax : ∀ shape ∈ shapes, ∀ j, (shape j).card ≤ maxSize j)
    (hBudget : packingBudget forbidden band used maxSize shapes < Fintype.card G) :
    ∃ shifts, legalPlacement forbidden band used shapes shifts := by
  classical
  induction shapes generalizing used with
  | nil => exact ⟨[], trivial⟩
  | cons shape shapes ih =>
    have hBlocked (j : J) : (blockedSites forbidden band used j).card ≤
        (forbidden j).card + (band j).card * ((used j).card + remainingSize (shape :: shapes) j) := by
      calc
        _ ≤ (forbidden j).card + (thickened (used j) (band j)).card := card_union_le _ _
        _ ≤ (forbidden j).card + (band j).card * ((used j).card + remainingSize (shape :: shapes) j) := by
          grw [card_thickened_le, Nat.mul_comm (used j).card]
          gcongr
          exact Nat.le_add_right _ _
    have hCost : (∑ j, (shape j).card * (blockedSites forbidden band used j).card) ≤
        packingBudget forbidden band used maxSize (shape :: shapes) := by
      exact sum_le_sum (fun j _ => Nat.mul_le_mul (hMax shape (by simp) j) (hBlocked j))
    have hNonempty : (goodShifts shape (blockedSites forbidden band used)).Nonempty := by
      rw [← card_pos]
      have h := goodShifts_card_add_bound shape (blockedSites forbidden band used)
      omega
    obtain ⟨z, hz⟩ := hNonempty
    have hBudget' : packingBudget forbidden band (updatedSites used shape z) maxSize shapes <
        Fintype.card G := by
      apply lt_of_le_of_lt _ hBudget
      apply sum_le_sum
      intro j _
      have hCard : (updatedSites used shape z j).card ≤ (used j).card + (shape j).card := by
        simpa [updatedSites] using (card_union_le (used j) (translated (shape j) z))
      have hRemaining : (updatedSites used shape z j).card + remainingSize shapes j ≤
          (used j).card + remainingSize (shape :: shapes) j := by
        simp only [remainingSize, List.map_cons, List.sum_cons]
        omega
      exact Nat.mul_le_mul_left _ (Nat.add_le_add_left (Nat.mul_le_mul_left _ hRemaining) _)
    obtain ⟨shifts, hs⟩ := ih (updatedSites used shape z) (fun s hs => hMax s (by simp [hs])) hBudget'
    exact ⟨z :: shifts, hz, hs⟩

omit [DecidableEq G] in
/-- The pointwise bound on a shift distribution controls every nonnegative
translated score by its total mass. -/
theorem translated_score_expectation (score weight : G → ℝ) (hScore : ∀ x, 0 ≤ score x)
    (hWeight : ∀ z, weight z ≤ 2 / (Fintype.card G : ℝ)) (x : G) :
    (∑ z, weight z * score (x - z)) ≤ (2 / (Fintype.card G : ℝ)) * ∑ y, score y := by
  have hSum : (∑ z, score (x - z)) = ∑ y, score y := by
    have hInv : Function.Involutive (fun z : G => x - z) := by
      intro z
      dsimp
      abel
    exact Fintype.sum_bijective _ hInv.bijective _ _ (fun _ => rfl)
  rw [← hSum, mul_sum]
  exact sum_le_sum (fun z _ => mul_le_mul_of_nonneg_right (hWeight z) (hScore (x - z)))

section ActualEdges

open CycleTrades WalkCycles

variable {ι : Type*}

def vertexTranslation (z : G) : Sum G G ≃ Sum G G :=
  Equiv.sumCongr (Equiv.addRight z) (Equiv.addRight z)

def edgeTranslation (z : G) : Edge ι G → Edge ι G
  | .positive i x y => .positive i (x + z) (y + z)
  | .negative i x y => .negative i (x + z) (y + z)

omit [Fintype G] [DecidableEq G] in
@[simp] theorem source_edgeTranslation (z : G) (e : Edge ι G) :
    (edgeTranslation z e).source = vertexTranslation z e.source := by cases e <;> rfl

omit [Fintype G] [DecidableEq G] in
@[simp] theorem target_edgeTranslation (z : G) (e : Edge ι G) :
    (edgeTranslation z e).target = vertexTranslation z e.target := by cases e <;> rfl

omit [Fintype G] [DecidableEq G] in
theorem edgeTranslation_valid (z : G) (a : ι → G) (e : Edge ι G) (hE : e.valid a) :
    (edgeTranslation z e).valid a := by
  cases e <;> simp only [Edge.valid, edgeTranslation] at *
  all_goals rw [← hE]; ac_rfl

omit [Fintype G] [DecidableEq G] in
theorem traces_edgeTranslation (z : G) (walk : List (Edge ι G)) (u v : Sum G G)
    (hTrace : Traces Edge.source Edge.target walk u v) :
    Traces Edge.source Edge.target (walk.map (edgeTranslation z))
      (vertexTranslation z u) (vertexTranslation z v) := by
  induction walk generalizing u with
  | nil =>
    exact congrArg (vertexTranslation z) hTrace
  | cons e rest ih =>
    simp only [Traces, List.map_cons, source_edgeTranslation, target_edgeTranslation] at *
    exact ⟨congrArg (vertexTranslation z) hTrace.1, ih _ hTrace.2⟩

omit [Fintype G] [DecidableEq G] in
theorem translated_cycle_trade (z : G) (a : ι → G) (walk : List (Edge ι G))
    (root : Sum G G) (hTrace : Traces Edge.source Edge.target walk root root)
    (hNodup : (walk.map Edge.source).Nodup) (hValid : ∀ e ∈ walk, e.valid a) :
    MatchingTrade (walk.map (edgeTranslation z)) ∧
      (∀ e ∈ walk.map (edgeTranslation z), e.valid a) ∧
      ((walk.map (edgeTranslation z)).filterMap Edge.positiveType = walk.filterMap Edge.positiveType) ∧
      ((walk.map (edgeTranslation z)).filterMap Edge.negativeType = walk.filterMap Edge.negativeType) := by
  have hTrace' := traces_edgeTranslation z walk root root hTrace
  have hNodup' : ((walk.map (edgeTranslation z)).map Edge.source).Nodup := by
    rw [List.map_map, show Edge.source ∘ edgeTranslation z =
      (vertexTranslation z) ∘ Edge.source from funext (source_edgeTranslation z), ← List.map_map]
    exact hNodup.map (vertexTranslation z).injective
  refine ⟨simpleClosedCycleIsTrade hTrace' hNodup', ?_, ?_, ?_⟩
  · intro e he
    obtain ⟨old, hOld, rfl⟩ := List.mem_map.1 he
    exact edgeTranslation_valid z a old (hValid old hOld)
  · have hTypes (e : Edge ι G) : (edgeTranslation z e).positiveType = e.positiveType := by
      cases e <;> rfl
    simp only [List.filterMap_map, Function.comp_def, hTypes]
  · have hTypes (e : Edge ι G) : (edgeTranslation z e).negativeType = e.negativeType := by
      cases e <;> rfl
    simp only [List.filterMap_map, Function.comp_def, hTypes]

end ActualEdges

end

end HarmoniousTrees.TradePlacement
