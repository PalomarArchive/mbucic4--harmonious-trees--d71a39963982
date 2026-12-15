module

public import HarmoniousTrees.TwoHubInteger
public import HarmoniousTrees.TwoHubCyclic

@[expose] public section

/-! Pick the cyclic cut to realize the exact number of leaves at the second hub. -/

namespace HarmoniousTrees.TwoShift

theorem abs_integerCorrection_le (radius : ℤ) (hRadius : 0 ≤ radius) (right : ℤ → Bool) :
    |integerCorrection radius right| ≤ 2 * radius + 1 := by
  classical
  unfold integerCorrection
  calc
    _ ≤ ∑ x ∈ Finset.Icc (-radius) radius, |rightWeight right x - if x < 0 then 1 else 0| :=
      Finset.abs_sum_le_sum_abs _ _
    _ ≤ ∑ _ ∈ Finset.Icc (-radius) radius, (1 : ℤ) := Finset.sum_le_sum (fun x _ => by
      cases h : right x <;> by_cases hx : x < 0 <;> simp [rightWeight, h, hx])
    _ = _ := by
      rw [Finset.sum_const, nsmul_eq_mul, mul_one, Int.card_Icc_of_le (-radius) radius (by omega)]
      omega

theorem rightRows_card {n : ℕ} [NeZero n] {step : ZMod n} {R C : Set (ZMod n)}
    {right : ZMod n → Bool} (flow : BinaryFlow step R C right) :
    (Nat.card {x : (Rᶜ : Set (ZMod n)) // right x.val = true} : ℤ) = ∑ x, rightWeight right x := by
  classical
  let Q : Set (ZMod n) := {x | right x = true}
  let : Fintype Q := Fintype.ofFinite _
  let e : Q ≃ {x : (Rᶜ : Set (ZMod n)) // right x.val = true} :=
    { toFun := fun x => ⟨⟨x.val, fun hx => by
        have h := flow.row x.val hx
        have he : right x.val = true := x.property
        rw [he] at h
        cases h⟩, x.property⟩
      invFun := fun x => ⟨x.val.val, x.property⟩
      left_inv := fun _ => rfl
      right_inv := fun _ => rfl }
  rw [← Nat.card_congr e]
  have hOne (x : ZMod n) : rightWeight right x = if x ∈ Q then 1 else 0 := by
    change ((right x).toNat : ℤ) = if right x = true then 1 else 0
    cases right x <;> rfl
  simp only [hOne]
  rw [← Finset.sum_filter, Finset.sum_subtype (p := fun x : ZMod n => x ∈ Q)
    (F := (inferInstance : Fintype Q)) _ (by intro x; simp)]
  simp [Nat.card_eq_fintype_card]

/-- When each side has room beyond the integer interval of the existing allocation, choose a
cut whose cyclic flow has precisely the required count of leaves at the second hub. -/
theorem BoundedIntegerFlow.choose_cut {n : ℕ} [NeZero n] {radius : ℤ} (hRadius : 0 ≤ radius)
    {usedRows usedCols : Set ℤ} {right : ℤ → Bool} (h : BoundedIntegerFlow radius usedRows usedCols right)
    (quota : ℕ) (hRight : 3 * radius + 3 ≤ (quota : ℤ))
    (hLeft : 3 * radius + 3 ≤ (n : ℤ) - quota) :
    ∃ cut : ℤ, ∃ direction : ZMod n → Bool,
      BinaryFlow 1 ((fun a : ℤ => (a : ZMod n)) '' usedRows)
        (insert (cut : ZMod n) ((fun a : ℤ => (a : ZMod n)) '' usedCols)) direction ∧
      Nat.card {x : (((fun a : ℤ => (a : ZMod n)) '' usedRows)ᶜ : Set (ZMod n)) //
        direction x.val = true} = quota := by
  let correction := integerCorrection radius right
  let cut := (n : ℤ) - quota + correction
  let direction := right ∘ representative (n := n) cut
  obtain ⟨hMin, hMax⟩ := abs_le.mp (abs_integerCorrection_le radius hRadius right)
  change -(2 * radius + 1) ≤ correction at hMin
  change correction ≤ 2 * radius + 1 at hMax
  have hCutLeft : cut - n < -radius := by dsimp [cut]; omega
  have hCutRight : radius < cut - 1 := by dsimp [cut]; omega
  have hCutUpper : radius < cut := by omega
  have hFlow := reduce_integer_flow cut usedRows usedCols right h.flow
    (fun x hx => ⟨hCutLeft.trans_le (h.rows hx).1, (h.rows hx).2.trans_lt hCutUpper⟩)
    (fun x hx => ⟨hCutLeft.trans_le (h.cols hx).1, (h.cols hx).2.trans_lt hCutUpper⟩)
    (h.left _ hCutLeft) (h.rightmost _ hCutRight)
  refine ⟨cut, direction, hFlow, ?_⟩
  have hSum := cyclic_count_of_integer_tail (n := n) cut radius right hRadius hCutLeft.le
    (by omega) h.left h.rightmost
  have hc := rightRows_card hFlow
  rw [hSum] at hc
  change (Nat.card {x : (((fun a : ℤ => (a : ZMod n)) '' usedRows)ᶜ : Set (ZMod n)) //
    direction x.val = true} : ℤ) = (n : ℤ) - cut + correction at hc
  have hQuota : (n : ℤ) - cut + correction = quota := by dsimp [cut]; ring
  exact_mod_cast hc.trans hQuota

end HarmoniousTrees.TwoShift
