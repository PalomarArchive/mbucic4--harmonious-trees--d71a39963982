module

public import HarmoniousTrees.Compact.PaletteIncidence
public import HarmoniousTrees.Compact.PaletteReserveScores

@[expose] public section

/-! A bounded segment cover controls every translated placement increment. -/

namespace HarmoniousTrees.Compact

open Finset TradePlacement

variable {I G : Type*} [Fintype I] [Fintype G] [AddCommGroup G] [DecidableEq G]

def translatedSegmentProbe (segment : Finset G) (shift : I → G) (i : I) : Finset G :=
  translated segment (-shift i)

theorem translatedSegmentProbe_card (segment : Finset G) (shift : I → G) (i : I) :
    (translatedSegmentProbe segment shift i).card = segment.card :=
  card_translated segment (-shift i)

theorem weightedShiftVisits_segment_le [Nonempty I] (r : ℕ) (centre step : G)
    (shape : Finset G) (z : G) (shift : I → G) (hShift : Function.Injective shift)
    (μ : I → ℝ) {M B : ℝ} (hM : 0 ≤ M) (hμ : ∀ i, 0 ≤ μ i) (hμM : ∀ i, μ i ≤ M)
    (cover : List (G × G))
    (hCover : ∀ s ∈ shape, ∃ p ∈ cover, s ∈ shiftSegment r p.1 p.2)
    (hIntersection : ∀ p ∈ cover, ∀ a b, (shiftSegment r a p.2 ∩ shiftSegment r b step).card ≤ 1)
    (hProbes : ∀ p ∈ cover,
      ((((univ : Finset I).image shift) ∩ badShifts (shiftSegment r (p.1 + z) p.2)
        (shiftSegment r centre step)).card : ℝ) ≤ B) :
    weightedShiftVisits shape μ (translatedSegmentProbe (shiftSegment r centre step) shift) z ≤
      cover.length * M * B := by
  classical
  let J := Fin cover.length
  let base (j : J) := (cover.get j).1 + z
  let increment (j : J) := (cover.get j).2
  let sites := translated shape z
  let labels := (univ : Finset I).image shift
  let weight (a : G) := μ (Function.invFun shift a)
  let S := shiftSegment r centre step
  have hCover' : sites ⊆ univ.biUnion (fun j : J => shiftSegment r (base j) (increment j)) := by
    intro s hs
    obtain ⟨y, hy, rfl⟩ := mem_image.mp hs
    obtain ⟨p, hp, hm⟩ := hCover y hy
    obtain ⟨j, hj⟩ := List.mem_iff_get.mp hp
    obtain ⟨k, hk, he⟩ := mem_image.mp hm
    refine mem_biUnion.mpr ⟨j, mem_univ _, mem_image.mpr ⟨k, hk, ?_⟩⟩
    simp only [base, increment, hj, ← he]
    abel
  have hInter' (j : J) (a : G) : (shiftSegment r (base j) (increment j) ∩ shiftSegment r a step).card ≤ 1 :=
    hIntersection (cover.get j) (List.get_mem _ _) _ _
  have hProbe' (j : J) :
      ((labels ∩ badShifts (shiftSegment r (base j) (increment j)) (shiftSegment r centre step)).card : ℝ) ≤ B :=
    hProbes (cover.get j) (List.get_mem _ _)
  have hScore := covered_trade_incidence_le r centre step base increment labels sites hCover' hInter'
    weight (fun x => hμ _) (fun x _ => hμM _) hM hProbe'
  have hSet (i : I) :
      sites ∩ translatedSegmentProbe S shift i = sites.filter (fun y => y + shift i ∈ S) := by
    ext y
    simp only [mem_inter, translatedSegmentProbe, translated, mem_image, mem_filter]
    constructor
    · rintro ⟨hy, x, hx, rfl⟩
      exact ⟨hy, by simpa only [add_assoc, neg_add_cancel, add_zero]⟩
    · rintro ⟨hy, hx⟩
      exact ⟨hy, y + shift i, hx, by simp⟩
  change (∑ i, μ i * ((sites ∩ translatedSegmentProbe S shift i).card : ℝ)) ≤ _
  simp_rw [hSet]
  rw [show (∑ i : I, μ i * ((sites.filter fun y => y + shift i ∈ S).card : ℝ)) =
      ∑ a ∈ labels, weight a * ((sites.filter fun y => y + a ∈ S).card : ℝ) from by
        rw [show labels = (univ : Finset I).image shift from rfl, sum_image hShift.injOn]
        apply sum_congr rfl
        intro i _
        simp only [weight, Function.leftInverse_invFun hShift i]]
  simpa only [J, Fintype.card_fin] using hScore

end HarmoniousTrees.Compact
