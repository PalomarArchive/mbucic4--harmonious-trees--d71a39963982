module

public import HarmoniousTrees.Compact.RadixRelations
public import HarmoniousTrees.Compact.ExactRelationTable
public import Mathlib.Data.Nat.Log

@[expose] public section

/-! A finite, signed catalogue contains every admissible flat-quota correction. -/

namespace HarmoniousTrees.Compact

open Finset CubeTransfers DigitTrades DistributedTrades CompactDense

variable {dim D n r : ℕ} [NeZero n]

abbrev PaletteRelationRow (dim D : ℕ) := ExactRelationRow dim D Unit

def paletteRelationCapacity (r : ℕ) (active : Cube dim → Bool) : PaletteRelationRow dim D → ℕ
  | .inl x => if active x then 1 else 0
  | .inr (.inl _) => 1
  | .inr (.inr (.inl (j, _))) => if j.val + 1 < D then 2 else 0
  | .inr (.inr (.inr (.inl _))) => 1
  | .inr (.inr (.inr (.inr _))) => 4 * r

def paletteRelationValue (r : ℕ) (a : Cube dim → ZMod n) (input coord : Cube dim → ℤ)
    (digits : ℕ → Cube dim → ℤ) : PaletteRelationRow dim D → ℤ
  | .inl x => input x - (∑ j : Fin D, (digit r (a x).val j.val : ℤ) * digits j x) - coord x
  | .inr (.inl x) => ∑ j : Fin D, (digit r n j.val : ℤ) * digits j x
  | .inr (.inr (.inl (j, x))) => (r : ℤ) * digits j x - digits (j.val + 1) x
  | .inr (.inr (.inr (.inl (_, e)))) => coord e.val.2 - coord e.val.1
  | .inr (.inr (.inr (.inr (j, e)))) => digits j e.val.2 - digits j e.val.1

theorem palette_relation_table_for_selection (hr : 2 ≤ r) (hBase : n < r ^ D)
    (active : Cube dim → Bool) (a : Cube dim → ZMod n) (selected : Cube dim → ℤ)
    (hSelected : ∀ x, |selected x| ≤ 1) (hActive : ∀ x, active x = false → selected x = 0)
    (hCyclic : (∑ x, (selected x : ZMod n) * a x) = 0) (hTotal : (∑ x, selected x) = 0) :
    ∃ chosen : Finset (Σ row : PaletteRelationRow dim D, Fin (paletteRelationCapacity r active row) × Bool),
      ∀ (input coord : Cube dim → ℤ) (digits : ℕ → Cube dim → ℤ),
        (∑ tok ∈ chosen, signedValue tok.2.2 (paletteRelationValue r a input coord digits tok.1)) =
          ∑ x, selected x * input x := by
  classical
  obtain ⟨modulus, carry, digitEx, coordEx, hM, hC, hEnd, hDigit, hCoord, hFormal⟩ :=
    palette_radix_relation_selection hr hBase a selected hSelected hCyclic hTotal
  let c := exactRowCoefficient (K := Unit) (b := D) selected modulus carry digitEx (fun _ => coordEx)
  have hAbsolute (row : PaletteRelationRow dim D) : |c row| ≤ (paletteRelationCapacity r active row : ℤ) := by
    rcases row with x | x | ⟨j, x⟩ | ⟨_, e⟩ | ⟨j, e⟩
    · cases he : active x
      · simp [c, exactRowCoefficient, paletteRelationCapacity, he, hActive x he]
      · simpa only [c, exactRowCoefficient, paletteRelationCapacity, he, ite_true, Nat.cast_one] using hSelected x
    · exact hM x
    · by_cases hj : j.val + 1 < D
      · simpa only [c, exactRowCoefficient, paletteRelationCapacity, ite_eq_left hj, Nat.cast_ofNat] using hC (j.val + 1) x
      · have hLast : j.val + 1 = D := by have := j.isLt; omega
        simp [c, exactRowCoefficient, paletteRelationCapacity, hLast, hEnd]
    · have h := hCoord.1 e.val.1 e.val.2
      simpa only [c, exactRowCoefficient, paletteRelationCapacity, abs_of_nonneg h.1, Nat.cast_one] using h.2
    · have h := (hDigit j j.isLt).1 e.val.1 e.val.2
      simpa only [c, exactRowCoefficient, paletteRelationCapacity, abs_of_nonneg h.1,
        Nat.cast_mul, Nat.cast_ofNat] using h.2
  obtain ⟨chosen, _, _, hEval⟩ := bounded_coefficients_have_signed_sublist (paletteRelationCapacity r active) c
    (fun row => by exact_mod_cast (show ((c row).natAbs : ℤ) ≤ paletteRelationCapacity r active row by
      simpa using hAbsolute row))
  refine ⟨chosen, fun input coord digits => ?_⟩
  rw [hEval]
  have hC₀ := hCoord.2.1
  have hD₀ (j : Fin D) := (hDigit j j.isLt).2.1
  have hLocal :
      (∑ x, radixRelationSum r D a selected modulus carry digits input coord x) =
        (∑ x, selected x * (input x -
          (∑ j : Fin D, (digit r (a x).val j.val : ℤ) * digits j x) - coord x)) +
        (∑ x, modulus x * (∑ j : Fin D, (digit r n j.val : ℤ) * digits j x)) +
        ∑ j : Fin D, ∑ x, carry (j.val + 1) x * ((r : ℤ) * digits j x - digits (j.val + 1) x) := by
    simp only [radixRelationSum, sum_add_distrib, ← Fin.sum_univ_eq_sum_range]
    rw [sum_comm (s := (univ : Finset (Cube dim))) (t := (univ : Finset (Fin D)))]
  have h := hFormal input coord digits
  rw [hLocal, ← Fin.sum_univ_eq_sum_range] at h
  simp only [PaletteRelationRow, ExactRelationRow, Fintype.sum_sum_type, Fintype.sum_prod_type, c,
    exactRowCoefficient, paletteRelationValue, Fintype.sum_unique]
  simp_rw [sum_cubeEdge_reverse _ _ hC₀, sum_cubeEdge_reverse _ _ (hD₀ _), sum_neg_distrib]
  linarith

theorem palette_relation_table_for_discrepancy {I : Type*} [Fintype I] [DecidableEq I]
    (hr : 2 ≤ r) (hBase : n < r ^ D) (shift : I → ZMod n) (mark : Cube dim → Option I) (fallback : I)
    (d : I → ℤ) (hTotal : ∑ i, d i = 0) (hCyclic : ∑ i, (d i : ZMod n) * shift i = 0)
    (hCapacity : ∀ i, |d i| ≤ ((univ.filter fun x => mark x = some i).card : ℤ)) :
    let active (x : Cube dim) := (mark x).isSome
    let inputType (x : Cube dim) := (mark x).getD fallback
    ∃ chosen : Finset (Σ row : PaletteRelationRow dim D, Fin (paletteRelationCapacity r active row) × Bool),
      ∀ (f : I → ℤ) (coord : Cube dim → ℤ) (digits : ℕ → Cube dim → ℤ),
        (∑ tok ∈ chosen, signedValue tok.2.2
          (paletteRelationValue r (shift ∘ inputType) (f ∘ inputType) coord digits tok.1)) = ∑ i, d i * f i := by
  classical
  intro active inputType
  obtain ⟨selected, hSelected, hNone, hCount⟩ := marked_coefficients mark d hCapacity
  have hFibre (f : I → ℤ) : ∑ x, selected x * f (inputType x) = ∑ i, d i * f i := by
    calc
      _ = ∑ x, ∑ i, (if mark x = some i then selected x else 0) * f i := by
        apply sum_congr rfl
        intro x _
        cases hx : mark x with
        | none => simp [hNone x hx]
        | some i => simp [inputType, hx, ite_mul]
      _ = ∑ i, ∑ x, (if mark x = some i then selected x else 0) * f i := sum_comm
      _ = _ := by
        apply sum_congr rfl
        intro i _
        rw [← sum_mul, ← sum_filter, hCount i]
  have hActive (x : Cube dim) (hx : active x = false) : selected x = 0 := by
    apply hNone x
    cases he : mark x <;> simp_all [active]
  have hSum : ∑ x, selected x = 0 := by simpa only [mul_one, hTotal] using hFibre (fun _ => 1)
  have hDisp : ∑ x, (selected x : ZMod n) * (shift ∘ inputType) x = 0 := by
    have he := congrArg (fun z : ℤ => (z : ZMod n)) (hFibre (fun i => ((shift i).val : ℤ)))
    simpa only [Int.cast_sum, Int.cast_mul, Int.cast_natCast, ZMod.natCast_zmod_val, Function.comp_apply, hCyclic] using he
  obtain ⟨chosen, hChosen⟩ := palette_relation_table_for_selection hr hBase active (shift ∘ inputType)
    selected hSelected hActive hDisp hSum
  exact ⟨chosen, fun f coord digits => (hChosen (f ∘ inputType) coord digits).trans (hFibre f)⟩

theorem exists_palette_marking {I : Type*} [Fintype I] [DecidableEq I] (demand : I → ℕ)
    (hDemand : 0 < ∑ i, demand i) :
    ∃ mark : Cube (Nat.log 2 (∑ i, demand i) + 1) → Option I,
      Fintype.card (Cube (Nat.log 2 (∑ i, demand i) + 1)) ≤ 2 * ∑ i, demand i ∧
      ∀ i, (univ.filter fun x => mark x = some i).card = demand i := by
  let H := ∑ i, demand i
  have hLower : H ≤ Fintype.card (Cube (Nat.log 2 H + 1)) := by
    rw [ReserveMarking.card_cube]
    exact (Nat.lt_pow_succ_log_self (by decide : 1 < 2) H).le
  obtain ⟨mark, hCard⟩ := ReserveMarking.exists_marks demand hLower
  refine ⟨mark, ?_, hCard⟩
  change Fintype.card (Cube (Nat.log 2 H + 1)) ≤ 2 * H
  rw [ReserveMarking.card_cube, pow_succ']
  exact Nat.mul_le_mul_left 2 (Nat.pow_log_le_self 2 (Nat.ne_of_gt hDemand))

end HarmoniousTrees.Compact
