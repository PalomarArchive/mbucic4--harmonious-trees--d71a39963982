module

public import HarmoniousTrees.Compact.PaletteFinish
public import HarmoniousTrees.Discrepancy
public import HarmoniousTrees.DigitTrades

@[expose] public section

/-! The rounded type discrepancy is a bounded vector in the trade lattice. -/

namespace HarmoniousTrees.Compact

open Finset DigitTrades Discrepancy

variable {U I : Type*} [Fintype U] [Fintype I] [DecidableEq I]

private theorem sum_matching_type_cards (type : U → I) :
    (∑ i, Nat.card {x // type x = i}) = Fintype.card U := by
  classical
  simp_rw [Nat.card_eq_fintype_card]
  rw [← Fintype.card_sigma]
  exact Fintype.card_congr (Equiv.sigmaFiberEquiv type)

omit [Fintype I] in
theorem classCount_eq_type_card (type : U → I) (i : I) :
    classCount (fun x _ => type x) (Equiv.refl U) i = (Nat.card {x // type x = i} : ℝ) := by
  classical
  let S := (univ : Finset U).filter (fun x => type x = i)
  let e : S ≃ {x // type x = i} := Equiv.subtypeEquivRight (fun _ => by simp [S])
  have hCard : S.card = Nat.card {x // type x = i} := by
    rw [← Fintype.card_coe, ← Nat.card_eq_fintype_card]
    exact Nat.card_congr e
  unfold classCount
  change ((@Finset.filter U _ (fun x => Classical.propDecidable (type x = i)) univ).card : ℝ) = _
  have hS : (@Finset.filter U _ (fun x => Classical.propDecidable (type x = i)) univ) = S := by
    ext x
    simp [S]
  rw [hS, hCard]

/-- The live matching has the same total displacement as the live row and
column inventories. The difference from the desired counts belongs to `Λ`. -/
theorem palette_rounding_delta {n : ℕ} [NeZero n] (shift : I → ZMod n)
    (row colour : U → ZMod n) (type : U → I) (q t D : I → ℕ)
    (hValid : ∀ x, row x + shift (type x) = colour x)
    (hTotal : (∑ i, q i) = (∑ i, t i) + Fintype.card U)
    (hBalance : (∑ x, colour x) - ∑ x, row x = ∑ i, ((q i : ℤ) - (t i : ℤ) : ℤ) • shift i)
    (hError : ∀ i, |classCount (fun x _ => type x) (Equiv.refl U) i - ((q i : ℝ) - t i)| ≤ (D i : ℝ)) :
    let delta (i : I) : ℤ := (q i : ℤ) - t i - Nat.card {x // type x = i}
    total delta = 0 ∧ displacement shift delta = 0 ∧ ∀ i, |delta i| ≤ (D i : ℤ) := by
  classical
  let delta (i : I) : ℤ := (q i : ℤ) - t i - Nat.card {x // type x = i}
  have hCount : (∑ i, (Nat.card {x // type x = i} : ℤ)) = (Fintype.card U : ℤ) := by
    exact_mod_cast sum_matching_type_cards type
  have hTotalZ : (∑ i, (q i : ℤ)) = (∑ i, (t i : ℤ)) + Fintype.card U := by exact_mod_cast hTotal
  refine ⟨?_, ?_, ?_⟩
  · simp only [total, sum_sub_distrib, hCount, hTotalZ]
    ring
  · have hFlow := typed_matching_displacement shift row colour type hValid
    rw [hBalance] at hFlow
    simp only [nsmul_eq_mul, ← Int.cast_smul_eq_zsmul (ZMod n), smul_eq_mul] at hFlow
    simp only [displacement, Int.cast_sub, Int.cast_natCast, sub_mul, sum_sub_distrib]
    rw [hFlow]
    simp only [Int.cast_sub, Int.cast_natCast, sub_mul, sum_sub_distrib, sub_self]
  · intro i
    have hi := hError i
    rw [classCount_eq_type_card] at hi
    change |(q i : ℤ) - t i - Nat.card {x // type x = i}| ≤ _
    exact_mod_cast (show |((q i : ℝ) - t i) - Nat.card {x // type x = i}| ≤ (D i : ℝ) from
      by simpa only [abs_sub_comm] using hi)

end HarmoniousTrees.Compact
