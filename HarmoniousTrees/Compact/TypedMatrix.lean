module

public import HarmoniousTrees.Compact.BalancedWeights
public import HarmoniousTrees.Compact.PathEnergy
public import HarmoniousTrees.Compact.SpectralEnergy

@[expose] public section

/-! Matrices on live rows and columns from the exact type weights. -/

namespace HarmoniousTrees.Compact

open Finset Discrepancy

variable {G I V : Type*} [AddCommGroup G] [Fintype G] [DecidableEq G] [Fintype I] [Fintype V]

noncomputable def typedMatrix (shift : I → G) (row col : V → G)
    (weight : I → G → ℝ) : Matrix V V ℝ :=
  fun x y => ∑ i, if row x + shift i = col y then weight i (row x) else 0

variable {shift : I → G} {row col : V → G} {weight : I → G → ℝ}

omit [Fintype G] [Fintype V] in
theorem typedMatrix_apply_of_type (hShift : Function.Injective shift) {x y : V} {i : I}
    (hType : row x + shift i = col y) : typedMatrix shift row col weight x y = weight i (row x) := by
  classical
  unfold typedMatrix
  rw [sum_eq_single i]
  · rw [ite_eq_left hType]
  · intro j _ hj
    apply ite_eq_right
    intro h
    exact hj (hShift (add_left_cancel (h.trans hType.symm)))
  · simp

omit [AddCommGroup G] [Fintype G] in
private theorem sum_eq_value_at_site (label : V → G) (hLabel : Function.Injective label)
    (site : G) (v : V) (hv : label v = site) (f : V → ℝ) :
    (∑ u : V, if label u = site then f u else 0) = f v := by
  classical
  have hEq (u : V) : label u = site ↔ u = v := by rw [← hv, hLabel.eq_iff]
  simp [hEq]

private theorem typedMatrix_row_sum_mul (hCol : Function.Injective col)
    (hSupport : ∀ i x, x ∉ liveShiftRows (univ.image row) (univ.image col) (shift i) → weight i x = 0)
    (x : V) (f : G → ℝ) :
    (∑ y, typedMatrix shift row col weight x y * f (col y)) =
      ∑ i, weight i (row x) * f (row x + shift i) := by
  classical
  simp only [typedMatrix, sum_mul, ite_mul, zero_mul]
  rw [sum_comm]
  apply sum_congr rfl
  intro i _
  by_cases h : ∃ y, col y = row x + shift i
  · obtain ⟨y, hy⟩ := h
    simp_rw [eq_comm (a := row x + shift i)]
    rw [sum_eq_value_at_site col hCol (row x + shift i) y hy, hy]
  · have hZero : weight i (row x) = 0 := hSupport i _ (by simp [h])
    have hNe (y : V) : row x + shift i ≠ col y := fun hy => h ⟨y, hy.symm⟩
    simp [hZero, hNe]

/-- Unit margins on the live sites give a doubly stochastic matrix of the same dimension. -/
theorem typedMatrix_doublyStochastic (hRow : Function.Injective row) (hCol : Function.Injective col)
    (hSupport : ∀ i x, x ∉ liveShiftRows (univ.image row) (univ.image col) (shift i) → weight i x = 0)
    (hNonneg : ∀ i x, 0 ≤ weight i x)
    (hRows : ∀ x, rowMargin weight (row x) = 1)
    (hColumns : ∀ y, columnMargin shift weight (col y) = 1) :
    DoublyStochastic (typedMatrix shift row col weight) := by
  classical
  constructor
  · intro x y
    apply sum_nonneg
    intro i _
    split_ifs
    · exact hNonneg i _
    · exact le_rfl
  · intro x
    have hm : (∑ y, typedMatrix shift row col weight x y) = rowMargin weight (row x) := by
      simpa only [mul_one, rowMargin] using typedMatrix_row_sum_mul hCol hSupport x (fun _ => 1)
    exact hm.trans (hRows x)
  · intro y
    rw [← hColumns y]
    simp only [typedMatrix, columnMargin]
    rw [sum_comm]
    apply sum_congr rfl
    intro i _
    simp_rw [eq_sub_iff_add_eq.symm]
    by_cases h : ∃ x, row x = col y - shift i
    · obtain ⟨x, hx⟩ := h
      rw [sum_eq_value_at_site row hRow (col y - shift i) x hx, hx]
    · have hZero : weight i (col y - shift i) = 0 := hSupport i _ (by simp [h])
      have hNe (x : V) : row x ≠ col y - shift i := fun hx => h ⟨x, hx⟩
      simp [hZero, hNe]

variable [Nonempty I]

noncomputable def typedMatrixClass (shift : I → G) (row col : V → G) (x y : V) : I :=
  Function.invFun shift (col y - row x)

omit [Fintype G] [DecidableEq G] [Fintype I] [Fintype V] in
theorem typedMatrixClass_eq (hShift : Function.Injective shift) {x y : V} {i : I}
    (hType : row x + shift i = col y) : typedMatrixClass shift row col x y = i := by
  unfold typedMatrixClass
  rw [← hType, add_sub_cancel_left]
  exact Function.leftInverse_invFun hShift i

omit [Fintype G] [Fintype V] in
/-- The class of any edge with positive weight is its actual shift. -/
theorem typedMatrixClass_spec (hShift : Function.Injective shift) {x y : V}
    (hPos : 0 < typedMatrix shift row col weight x y) :
    row x + shift (typedMatrixClass shift row col x y) = col y := by
  classical
  by_cases h : ∃ i, row x + shift i = col y
  · obtain ⟨i, hi⟩ := h
    rwa [typedMatrixClass_eq hShift hi]
  · have hNe (i : I) : row x + shift i ≠ col y := fun hi => h ⟨i, hi⟩
    simp [typedMatrix, hNe] at hPos

/-- Classification by shifts preserves each exact target mass. -/
theorem typedMatrix_classMass (hShift : Function.Injective shift) (hRow : Function.Injective row)
    (hCol : Function.Injective col)
    (hSupport : ∀ i x, x ∉ liveShiftRows (univ.image row) (univ.image col) (shift i) → weight i x = 0)
    (i : I) : classMass (typedMatrix shift row col weight) (typedMatrixClass shift row col) i =
      ∑ x, weight i x := by
  classical
  unfold classMass
  have hCell (x y : V) :
      (if typedMatrixClass shift row col x y = i then typedMatrix shift row col weight x y else 0) =
        (if row x + shift i = col y then weight i (row x) else 0) := by
    by_cases h : ∃ j, row x + shift j = col y
    · obtain ⟨j, hj⟩ := h
      rw [typedMatrixClass_eq hShift hj, typedMatrix_apply_of_type hShift hj]
      have hEq : row x + shift i = col y ↔ j = i := by
        rw [← hj, add_right_inj, hShift.eq_iff, eq_comm]
      by_cases hji : j = i <;> simp [hEq, hji]
    · have hNe (j : I) : row x + shift j ≠ col y := fun hj => h ⟨j, hj⟩
      simp [typedMatrix, hNe]
  simp_rw [hCell]
  rw [sum_supported_rows row hRow (weight i) (fun x hx => hSupport i x (by simp [hx]))]
  apply sum_congr rfl
  intro x _
  by_cases h : ∃ y, col y = row x + shift i
  · obtain ⟨y, hy⟩ := h
    simp_rw [eq_comm (a := row x + shift i)]
    exact sum_eq_value_at_site col hCol (row x + shift i) y hy (fun _ => weight i (row x))
  · have hZero : weight i (row x) = 0 := hSupport i _ (by simp [h])
    have hNe (y : V) : row x + shift i ≠ col y := fun hy => h ⟨y, hy.symm⟩
    simp [hNe, hZero]

omit [Nonempty I] in
theorem typedMatrix_energy (hRow : Function.Injective row) (hCol : Function.Injective col)
    (hSupport : ∀ i x, x ∉ liveShiftRows (univ.image row) (univ.image col) (shift i) → weight i x = 0)
    (value : Sum G G → ℝ) :
    matrixEnergy (typedMatrix shift row col weight)
      (fun x => value (.inl (row x))) (fun y => value (.inr (col y))) =
      ∑ i, ∑ x, weight i x * cellEnergy shift value i x := by
  unfold matrixEnergy
  calc
    _ = ∑ x : V, ∑ i, weight i (row x) * cellEnergy shift value i (row x) := by
      exact sum_congr rfl (fun x _ => typedMatrix_row_sum_mul hCol hSupport x
        (fun y => (value (.inl (row x)) - value (.inr y)) ^ 2))
    _ = _ := by
      rw [sum_comm]
      apply sum_congr rfl
      intro i _
      exact (sum_supported_rows row hRow (fun x => weight i x * cellEnergy shift value i x)
        (fun x hx => by rw [hSupport i x (by simp [hx]), zero_mul])).symm

variable [DecidableEq I] [DecidableEq V]
variable {Sample : Sum V V → Type*} [∀ z, Fintype (Sample z)]

/-- The exact weights and the congestion bound suffice to round to an actual live matching. -/
theorem MarginPathFamily.round_typed_weights (P : MarginPathFamily shift row col Sample)
    (hShift : Function.Injective shift) (hRow : Function.Injective row) (hCol : Function.Injective col)
    (hSupport : ∀ i x, x ∉ liveShiftRows (univ.image row) (univ.image col) (shift i) → weight i x = 0)
    (hNonneg : ∀ i x, 0 ≤ weight i x)
    (hRows : ∀ x, rowMargin weight (row x) = 1)
    (hColumns : ∀ y, columnMargin shift weight (col y) = 1)
    (target : I → ℝ) (hTarget : ∀ i, ∑ x, weight i x = target i)
    (hN : 2 ≤ Fintype.card V) {L : ℕ} {K : ℝ} (hGap : 1 ≤ (L : ℝ) * K)
    (hLength : ∀ r p, (P.path (.inl r) p).length ≤ L)
    (hLoad : ∀ i x, (∑ r : V, P.meanLoad (.inl r) i x) ≤ K * weight i x)
    (hUniform : ∀ x, P.rowMass x = (∑ s : V, if row s = x then 1 else 0) / (Fintype.card V : ℝ)) :
    ∃ (M : Equiv.Perm V) (type : V → I), (∀ x, row x + shift (type x) = col (M x)) ∧
      ∀ i, |classCount (fun x _ => type x) (Equiv.refl V) i - target i| ≤
        scale (roundingLength (Fintype.card V) (1 / ((L : ℝ) * K))) (target i) *
          Real.log (8 * (Fintype.card I : ℝ)) := by
  classical
  have hNCast : 0 < (Fintype.card V : ℝ) := Nat.cast_pos.mpr (by omega)
  let _ : Nonempty V := Fintype.card_pos_iff.mp (by omega)
  let X := typedMatrix shift row col weight
  have hX : DoublyStochastic X := typedMatrix_doublyStochastic hRow hCol hSupport hNonneg hRows hColumns
  have hEnergy (f g : V → ℝ) (hf : ∑ x, f x = 0) (hfUnit : ∑ x, f x ^ 2 = 1)
      (_ : ∑ x, g x ^ 2 = 1) : 2 ≤ ((L : ℝ) * K) * matrixEnergy X f g := by
    let value := Sum.elim (f ∘ Function.invFun row) (g ∘ Function.invFun col)
    have hR (x : V) : value (.inl (row x)) = f x := by
      change f (Function.invFun row (row x)) = f x
      rw [Function.leftInverse_invFun hRow x]
    have hC (x : V) : value (.inr (col x)) = g x := by
      change g (Function.invFun col (col x)) = g x
      rw [Function.leftInverse_invFun hCol x]
    have hCells := typedMatrix_energy hRow hCol hSupport value
    simp only [hR, hC] at hCells
    change matrixEnergy X f g = _ at hCells
    have hBound := P.row_pair_energy_bound_of_capacity value (fun i x => K * weight i x)
      hLength hLoad hUniform
    simp only [hR, ← sum_div, centered_pair_energy f hf, hfUnit, mul_one,
      mul_assoc K, ← mul_sum, ← hCells] at hBound
    have hEq : 2 * (Fintype.card V : ℝ) / (Fintype.card V : ℝ) = 2 := by
      field_simp
    rw [hEq, ← mul_assoc] at hBound
    exact hBound
  have hPos : 0 < (L : ℝ) * K := by linarith
  obtain ⟨M, hM, hBound⟩ := quantitative_rounding_of_mean_zero X hX
    (typedMatrixClass shift row col) hN (one_div_pos.mpr hPos) ((div_le_one hPos).mpr hGap)
    (mean_zero_norm_of_path_energy X hX hGap hEnergy)
  refine ⟨M, fun x => typedMatrixClass shift row col x (M x),
    fun x => typedMatrixClass_spec hShift (hM x), ?_⟩
  intro i
  have hMass : classMass X (typedMatrixClass shift row col) i = target i :=
    (typedMatrix_classMass hShift hRow hCol hSupport i).trans (hTarget i)
  rw [← hMass]
  exact hBound i

end HarmoniousTrees.Compact
