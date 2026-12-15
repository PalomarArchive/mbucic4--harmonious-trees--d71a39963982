module

public import HarmoniousTrees.Compact.PaletteBlockSurvival

@[expose] public section

/-! The segment incidence bounds make the raw palette walks survive deletion. -/

namespace HarmoniousTrees.Compact

open Finset CycleTrades DenseExact

variable {n : ℕ} [NeZero n] {I : Type*} [Fintype I]

theorem probability_dead_palette_word_le_of_incidences
    {A : Type*} [Fintype A] (shift : I → ZMod n) {r D : ℕ} (hr : 0 < r) (hD : 0 < D)
    (law : FiniteLaw I) (digits : FiniteLaw A)
    (residue : A → ZMod n) (groups : A → ∀ j : Fin D, DigitPathGroup shift (r ^ j.val : ℕ))
    (forward : Bool) (base : ZMod n) (rows columns : Finset (ZMod n)) {δ : ℝ} (hδ : 0 ≤ δ)
    (hStart : liveSite rows columns (sideVertex forward base))
    (hRows : ∀ j : Fin D, ∀ x, ∑ y ∈ shiftSegment r x ((r ^ j.val : ℕ) : ZMod n),
      (if y ∈ rows then shiftAverage shift law.weight (deletedSiteIndicator columns) y else 0) ≤ δ)
    (hColumns : ∀ j : Fin D, ∀ x, ∑ y ∈ shiftSegment r x ((r ^ j.val : ℕ) : ZMod n),
      shiftAverage (fun i => -shift i) law.weight (deletedSiteIndicator rows) y ≤ δ) :
    (digits.pair (law.pair law)).probability (fun p => ¬ ∀ e ∈
      realisedWord shift (paletteWord shift r D p.2 (residue p.1) (groups p.1)) (sideVertex forward base),
        isLiveEdge rows columns e) ≤ (2 + 4 * (D : ℝ)) * (2 * δ) := by
  classical
  let P := shiftAverage shift law.weight
  let Pstar := shiftAverage (fun i => -shift i) law.weight
  let a := deletedSiteIndicator rows
  let b := deletedSiteIndicator columns
  let u (x : ZMod n) := if x ∈ rows then P b x else 0
  let v := Pstar a
  have hIndicator (S : Finset (ZMod n)) (x : ZMod n) : 0 ≤ deletedSiteIndicator S x := by
    unfold deletedSiteIndicator
    split_ifs <;> norm_num
  have hP (f : ZMod n → ℝ) (hf : ∀ x, 0 ≤ f x) (x : ZMod n) : 0 ≤ P f x :=
    sum_nonneg (fun i _ => mul_nonneg (law.nonnegative i) (hf _))
  have hPstar (f : ZMod n → ℝ) (hf : ∀ x, 0 ≤ f x) (x : ZMod n) : 0 ≤ Pstar f x :=
    sum_nonneg (fun i _ => mul_nonneg (law.nonnegative i) (hf _))
  have hU (x : ZMod n) : 0 ≤ u x := by
    unfold u
    split_ifs
    · exact hP b (hIndicator columns) x
    · exact le_rfl
  have hV (x : ZMod n) : 0 ≤ v x := hPstar a (hIndicator rows) x
  have hAt (j : Fin D) (x : ZMod n) :
      x ∈ shiftSegment r x ((r ^ j.val : ℕ) : ZMod n) :=
    mem_image.mpr ⟨0, mem_range.mpr (Nat.zero_lt_succ r), by simp⟩
  have hSingle (f : ZMod n → ℝ) (hf : ∀ x, 0 ≤ f x) (j : Fin D) (x : ZMod n) :
      f x ≤ ∑ y ∈ shiftSegment r x ((r ^ j.val : ℕ) : ZMod n), f y :=
    single_le_sum (fun y _ => hf y) (hAt j x)
  have hTwo (j : Fin D) :
      (∀ x, (∑ y ∈ shiftSegment r x ((r ^ j.val : ℕ) : ZMod n), P v y) ≤ δ) ∧
      (∀ x, (∑ y ∈ shiftSegment r x ((r ^ j.val : ℕ) : ZMod n), Pstar (P b) y) ≤ 2 * δ) := by
    have h := palette_two_step_deletion_bounds shift law.weight law.nonnegative law.total
      (univ \ rows) (univ \ columns) r ((r ^ j.val : ℕ) : ZMod n) δ
    simp only [mem_sdiff, mem_univ, true_and, ite_not] at h
    exact h (hRows j) (hColumns j)
  have hQR (j : Fin D) := (hTwo j).1
  have hQC (j : Fin D) := (hTwo j).2
  have hRow (j : Fin D) (x : ZMod n) :
      (∑ y ∈ shiftSegment r x ((r ^ j.val : ℕ) : ZMod n), doubleAverage shift law.weight forward a y) ≤ 2 * δ := by
    have h : doubleAverage shift law.weight forward a = P v := by
      funext y
      cases forward
      · exact doubleAverage_agrees shift law.weight a y
      · rfl
    rw [h]
    exact (hQR j x).trans (by linarith)
  have hCol (j : Fin D) (x : ZMod n) :
      (∑ y ∈ shiftSegment r x ((r ^ j.val : ℕ) : ZMod n), doubleAverage shift law.weight forward b y) ≤ 2 * δ := by
    have h : doubleAverage shift law.weight forward b = Pstar (P b) := by
      funext y
      cases forward
      · rfl
      · exact (doubleAverage_agrees shift law.weight b y).symm
    rw [h]
    exact hQC j x
  let j₀ : Fin D := ⟨0, hD⟩
  refine probability_dead_palette_word_le shift hr law digits residue groups forward base rows columns
    (2 * δ) hStart ?_ ?_ hRow hCol
  · cases forward
    · change v base ≤ 2 * δ
      exact ((hSingle v hV j₀ base).trans (hColumns j₀ base)).trans (by linarith)
    · have hBase : base ∈ rows := hStart
      change P b base ≤ 2 * δ
      have hValue : u base = P b base := ite_eq_left hBase
      rw [← hValue]
      exact ((hSingle u hU j₀ base).trans (hRows j₀ base)).trans (by linarith)
  · cases forward
    · change Pstar (P b) base ≤ 2 * δ
      exact (hSingle (Pstar (P b)) (hPstar _ (hP _ (hIndicator columns))) j₀ base).trans (hQC j₀ base)
    · change P v base ≤ 2 * δ
      exact ((hSingle (P v) (hP _ hV) j₀ base).trans (hQR j₀ base)).trans (by linarith)

end HarmoniousTrees.Compact
