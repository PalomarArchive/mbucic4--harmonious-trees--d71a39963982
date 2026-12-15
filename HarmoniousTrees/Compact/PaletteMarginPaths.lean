module

public import HarmoniousTrees.Compact.PaletteSampling
public import HarmoniousTrees.Compact.LivePathFamily
public import HarmoniousTrees.Compact.PaletteJoinedBounds

@[expose] public section

/-! Transfer all three raw-walk load bounds to the uniform live path family. -/

namespace HarmoniousTrees.Compact

open Finset DenseExact CycleTrades

universe u v t

variable {n : ℕ} [NeZero n] {I : Type u} {A : Type v} {U : Type t}
variable [Fintype I] [DecidableEq I] [Fintype A] [Fintype U] [Nonempty U]

theorem exists_palette_margin_paths (shift : I → ZMod n) {r D : ℕ}
    (hr : 0 < r) (hD : 0 < D) (hBase : n ≤ r ^ D)
    (initial : FiniteLaw I) (groups : FiniteLaw A)
    (choose : A → ∀ j : Fin D, DigitPathGroup shift (r ^ j.val : ℕ))
    (rows cols : Finset (ZMod n)) (row col : U → ZMod n)
    (hRow : ∀ s, row s ∈ rows) (hCol : ∀ s, col s ∈ cols)
    {δ : ℝ} (hδ : 0 ≤ δ) (hSmall : (2 + 4 * (D : ℝ)) * (2 * δ) ≤ 1 / 4)
    (hRows : ∀ j : Fin D, ∀ x, ∑ y ∈ shiftSegment r x ((r ^ j.val : ℕ) : ZMod n),
      (if y ∈ rows then shiftAverage shift initial.weight (deletedSiteIndicator cols) y else 0) ≤ δ)
    (hCols : ∀ j : Fin D, ∀ x, ∑ y ∈ shiftSegment r x ((r ^ j.val : ℕ) : ZMod n),
      shiftAverage (fun i => -shift i) initial.weight (deletedSiteIndicator rows) y ≤ δ)
    (u v : U → ℝ) (hu₀ : ∀ s, 0 ≤ u s) (hv₀ : ∀ s, 0 ≤ v s)
    {m : ℝ} (hu : ∑ s, u s ≤ m) (hv : ∑ s, v s ≤ m)
    (B C E : I → ℝ) (hE : ∀ i, 0 ≤ E i) :
    let L := (2 + 4 * D * (r - 1)) + (2 + 4 * D * (r - 1))
    let raw (forward : Bool) (start : ZMod n) (i : I) (x : ZMod n) :=
      (paletteDrawLaw initial groups).expect (fun p =>
        pathLoad (realisedWord shift (paletteDrawWord shift r D choose p) (sideVertex forward start)) i x)
    (∀ i x, (∑ s, raw true (row s) i x) ≤ B i) →
    (∀ i x, (∑ s, raw false (col s) i x) ≤ B i) →
    (∀ i x, (∑ s, u s * raw true (row s) i x) ≤ C i) →
    (∀ i x, (∑ s, v s * raw false (col s) i x) ≤ C i) →
    (∀ s i, (∑ x, raw true (row s) i x) ≤ E i) →
    (∀ s i, (∑ x, raw false (col s) i x) ≤ E i) →
    ∃ (Sample : Sum U U → Type (max u v t)) (finite : ∀ z, Fintype (Sample z)),
      let _ := finite
      ∃ P : MarginPathFamily shift row col Sample,
        (∀ z p, (P.path z p).length ≤ L) ∧
        (∀ z p e, e ∈ P.path z p → isLiveEdge rows cols e) ∧
        (∀ x, P.rowMass x = (∑ s, if row s = x then 1 else 0) / (Fintype.card U : ℝ)) ∧
        (∀ i x, (∑ s, P.meanLoad (.inl s) i x) + (∑ s, P.meanLoad (.inr s) i x) ≤ 8 * B i) ∧
        (∀ i x, P.weightedLoad u v i x ≤ 4 * (C i + (m / (Fintype.card U : ℝ)) * B i)) ∧
        ∀ i, (∑ x, P.weightedLoad u v i x) ≤ 8 * m * E i := by
  classical
  intro L raw hUR hUC hWR hWC hTR hTC
  have hRaw (forward : Bool) (start : ZMod n) (i : I) (x : ZMod n) : 0 ≤ raw forward start i x := by
    have h := (paletteDrawLaw initial groups).expect_le
      (f := fun _ => 0)
      (g := fun p => pathLoad
        (realisedWord shift (paletteDrawWord shift r D choose p) (sideVertex forward start)) i x)
      (fun _ => pathLoad_nonneg _ i x)
    rw [FiniteLaw.expect_const] at h
    exact h
  choose rowWalk hRW using fun s => exists_uniform_live_palette_walk shift hr hD hBase initial groups
    choose true rows cols row s hδ hSmall hRow hRows hCols
  choose colWalk hCW using fun s => exists_uniform_live_palette_walk shift hr hD hBase initial groups
    choose false rows cols col s hδ hSmall hCol hRows hCols
  obtain ⟨Sample, finite, P, hLen, hPath, hMassRow, _, hR, hC⟩ :=
    exists_margin_path_family rows cols rowWalk colWalk
  let rLoad (s : U) i x := P.meanLoad (.inl s) i x
  let cLoad (s : U) i x := P.meanLoad (.inr s) i x
  have hRBound (s : U) (i : I) (x : ZMod n) : rLoad s i x ≤
      2 * (raw true (row s) i x + (∑ s', raw true (row s') i x) / (Fintype.card U : ℝ)) :=
    (hR s i x).le.trans (hRW s i x)
  have hCBound (s : U) (i : I) (x : ZMod n) : cLoad s i x ≤
      2 * (raw false (col s) i x + (∑ s', raw false (col s') i x) / (Fintype.card U : ℝ)) :=
    (hC s i x).le.trans (hCW s i x)
  have hTotalJoin (place : U → ZMod n) (forward : Bool) (load : U → I → ZMod n → ℝ)
      (hBound : ∀ s i x, load s i x ≤
        2 * (raw forward (place s) i x + (∑ t, raw forward (place t) i x) / (Fintype.card U : ℝ)))
      (s : U) (i : I) :
      (∑ x, load s i x) ≤ 2 * ((∑ x, raw forward (place s) i x) +
        (∑ t, ∑ x, raw forward (place t) i x) / (Fintype.card U : ℝ)) := by
    refine (sum_le_sum (fun x _ => hBound s i x)).trans_eq ?_
    rw [← mul_sum, sum_add_distrib, ← sum_div,
      show (∑ x, ∑ t, raw forward (place t) i x) = ∑ t, ∑ x, raw forward (place t) i x from sum_comm]
  refine ⟨Sample, finite, P, hLen, hPath, hMassRow, ?_, ?_, ?_⟩
  · intro i x
    have a := joined_unit_cost_le (fun s => raw true (row s) i x) (fun s => rLoad s i x) (B i)
      (hUR i x) (fun s => hRBound s i x)
    have b := joined_unit_cost_le (fun s => raw false (col s) i x) (fun s => cLoad s i x) (B i)
      (hUC i x) (fun s => hCBound s i x)
    change (∑ s, rLoad s i x) + (∑ s, cLoad s i x) ≤ _
    linarith
  · intro i x
    have a := joined_weighted_cost_le u (fun s => raw true (row s) i x) (fun s => rLoad s i x)
      hu₀ hu (fun s => hRaw true (row s) i x) (hUR i x) (hWR i x) (fun s => hRBound s i x)
    have b := joined_weighted_cost_le v (fun s => raw false (col s) i x) (fun s => cLoad s i x)
      hv₀ hv (fun s => hRaw false (col s) i x) (hUC i x) (hWC i x) (fun s => hCBound s i x)
    change (∑ s, u s * rLoad s i x) + (∑ s, v s * cLoad s i x) ≤ _
    linarith
  · intro i
    have a := joined_total_weighted_cost_le u (fun s => ∑ x, raw true (row s) i x)
      (fun s => ∑ x, rLoad s i x) hu₀ hu (hE i) (fun s => hTR s i)
      (fun s => hTotalJoin row true rLoad hRBound s i)
    have b := joined_total_weighted_cost_le v (fun s => ∑ x, raw false (col s) i x)
      (fun s => ∑ x, cLoad s i x) hv₀ hv (hE i) (fun s => hTC s i)
      (fun s => hTotalJoin col false cLoad hCBound s i)
    have eRow : (∑ x, ∑ s, u s * rLoad s i x) = ∑ s, u s * ∑ x, rLoad s i x := by
      rw [sum_comm]
      simp only [mul_sum]
    have eCol : (∑ x, ∑ s, v s * cLoad s i x) = ∑ s, v s * ∑ x, cLoad s i x := by
      rw [sum_comm]
      simp only [mul_sum]
    change (∑ x, ((∑ s, u s * rLoad s i x) + (∑ s, v s * cLoad s i x))) ≤ _
    rw [sum_add_distrib, eRow, eCol]
    linarith

end HarmoniousTrees.Compact
