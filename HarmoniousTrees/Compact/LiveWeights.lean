module

public import HarmoniousTrees.Compact.WeightTransfer

@[expose] public section

/-! The initial live-edge weights and the mask used in the compact matching proof. -/

namespace HarmoniousTrees.Compact

open Finset
open scoped BigOperators

variable {G I : Type*} [AddCommGroup G] [Fintype G] [DecidableEq G]

def translateBack (columns : Finset G) (a : G) : Finset G := columns.image (· - a)

omit [Fintype G] in
@[simp] theorem translateBack_card (columns : Finset G) (a : G) :
    (translateBack columns a).card = columns.card :=
  Finset.card_image_of_injective _ sub_left_injective

omit [Fintype G] in
@[simp] theorem mem_translateBack {columns : Finset G} {a x : G} :
    x ∈ translateBack columns a ↔ x + a ∈ columns := by
  constructor
  · intro hx
    obtain ⟨y, hy, rfl⟩ := mem_image.mp hx
    simpa using hy
  · intro hx
    exact mem_image.mpr ⟨x + a, hx, add_sub_cancel_right _ _⟩

def liveShiftRows (rows columns : Finset G) (a : G) : Finset G :=
  rows ∩ translateBack columns a

omit [Fintype G] in
@[simp] theorem mem_liveShiftRows {rows columns : Finset G} {a x : G} :
    x ∈ liveShiftRows rows columns a ↔ x ∈ rows ∧ x + a ∈ columns := by
  simp [liveShiftRows]

theorem liveShiftRows_bounds (rows columns : Finset G) (a : G) :
    rows.card + columns.card ≤ Fintype.card G + (liveShiftRows rows columns a).card ∧
      (liveShiftRows rows columns a).card ≤ rows.card := by
  have hUnion := card_le_univ (rows ∪ translateBack columns a)
  have hCount := card_union_add_card_inter rows (translateBack columns a)
  rw [translateBack_card, ← liveShiftRows] at hCount
  exact ⟨by omega, card_le_card inter_subset_left⟩

theorem common_liveShiftRows_deletions (rows columns : Finset G) (a b : G) {m : ℕ}
    (hRows : Fintype.card G - rows.card ≤ m) (hCols : Fintype.card G - columns.card ≤ m) :
    (univ \ (liveShiftRows rows columns a ∩ liveShiftRows rows columns b)).card ≤ 3 * m := by
  let deadRows := univ \ rows
  let deadA := univ \ translateBack columns a
  let deadB := univ \ translateBack columns b
  have h₀ : deadRows.card ≤ m := by simpa [deadRows, card_sdiff] using hRows
  have h₁ : deadA.card ≤ m := by simpa [deadA, card_sdiff] using hCols
  have h₂ : deadB.card ≤ m := by simpa [deadB, card_sdiff] using hCols
  have hSet : univ \ (liveShiftRows rows columns a ∩ liveShiftRows rows columns b) =
      deadRows ∪ (deadA ∪ deadB) := by
    ext x
    simp only [deadRows, deadA, deadB, liveShiftRows, mem_sdiff, mem_union, mem_inter, mem_univ, true_and]
    tauto
  rw [hSet]
  have hAB : (deadA ∪ deadB).card ≤ 2 * m := (card_union_le deadA deadB).trans (by omega)
  exact (card_union_le _ _).trans ((add_le_add h₀ hAB).trans (by omega))

noncomputable def initialLiveWeights (rows columns : Finset G) (a : I → G) (μ : I → ℝ)
    (i : I) (x : G) : ℝ :=
  if x ∈ liveShiftRows rows columns (a i) then
    ((rows.card : ℝ) / (liveShiftRows rows columns (a i)).card) * μ i
  else 0

theorem initialLiveWeights_type_sum (rows columns : Finset G) (a : I → G) (μ : I → ℝ)
    (i : I) (hLive : 0 < (liveShiftRows rows columns (a i)).card) :
    ∑ x, initialLiveWeights rows columns a μ i x = rows.card * μ i := by
  unfold initialLiveWeights
  rw [← sum_filter]
  have hEq : univ.filter (fun x => x ∈ liveShiftRows rows columns (a i)) =
      liveShiftRows rows columns (a i) := by ext; simp
  rw [hEq, sum_const, nsmul_eq_mul]
  have hPos : 0 < ((liveShiftRows rows columns (a i)).card : ℝ) := by exact_mod_cast hLive
  field_simp [hPos.ne']

theorem initialLiveWeights_entry_ge (rows columns : Finset G) (a : I → G) (μ : I → ℝ)
    (i : I) (x : G) (hx : x ∈ liveShiftRows rows columns (a i)) (hμ : 0 ≤ μ i) :
    μ i ≤ initialLiveWeights rows columns a μ i x := by
  have hCard : 0 < ((liveShiftRows rows columns (a i)).card : ℝ) :=
    Nat.cast_pos.mpr (card_pos.mpr ⟨x, hx⟩)
  have hLe : ((liveShiftRows rows columns (a i)).card : ℝ) ≤ (rows.card : ℝ) := by
    exact_mod_cast (liveShiftRows_bounds rows columns (a i)).2
  rw [initialLiveWeights, ite_eq_left hx]
  exact (one_mul (μ i)).symm.le.trans (mul_le_mul_of_nonneg_right ((one_le_div hCard).mpr hLe) hμ)

noncomputable def liveMoveMask (rows columns : Finset G) (a : I → G) (μ : I → ℝ)
    (load : I → G → ℝ) (i j : I) (x : G) : ℝ :=
  if x ∈ liveShiftRows rows columns (a i) ∩ liveShiftRows rows columns (a j) then
    2 * load i x / μ i
  else 1

omit [Fintype G] in
theorem liveMoveMask_bounds (rows columns : Finset G) (a : I → G) (μ : I → ℝ) (load : I → G → ℝ)
    (i j : I) (x : G) (hμ : 0 ≤ μ i) (hLoad : 0 ≤ load i x) (hCap : load i x ≤ μ i / 4) :
    liveMoveMask rows columns a μ load i j x ∈ Set.Icc (0 : ℝ) 1 := by
  unfold liveMoveMask
  split_ifs
  · by_cases he : μ i = 0
    · simp [he]
    · have hp : 0 < μ i := lt_of_le_of_ne hμ (Ne.symm he)
      exact ⟨div_nonneg (mul_nonneg zero_le_two hLoad) hμ, (div_le_one hp).mpr (by linarith)⟩
  · norm_num

omit [Fintype G] in
theorem liveMoveMask_load (rows columns : Finset G) (a : I → G) (μ : I → ℝ) (load : I → G → ℝ)
    (i j : I) (x : G)
    (hx : x ∈ liveShiftRows rows columns (a i) ∩ liveShiftRows rows columns (a j))
    (hLoad : 0 ≤ load i x) (hCap : load i x ≤ μ i / 4) :
    μ i * liveMoveMask rows columns a μ load i j x = 2 * load i x := by
  rw [liveMoveMask, ite_eq_left hx]
  by_cases he : μ i = 0
  · have hZero : load i x = 0 := by rw [he] at hCap; linarith
    simp [he, hZero]
  · field_simp

theorem liveMoveMask_sum (rows columns : Finset G) (a : I → G) (μ : I → ℝ) (load : I → G → ℝ)
    (i j : I) {m : ℕ} {W : ℝ} (hW : 0 ≤ W) (hμ : 0 ≤ μ i) (hLoad : ∀ x, 0 ≤ load i x)
    (hTotal : ∑ x, load i x ≤ m * W * μ i)
    (hRows : Fintype.card G - rows.card ≤ m) (hCols : Fintype.card G - columns.card ≤ m) :
    ∑ x, liveMoveMask rows columns a μ load i j x ≤ 3 * (m : ℝ) + 2 * m * W := by
  let allowed := liveShiftRows rows columns (a i) ∩ liveShiftRows rows columns (a j)
  let bad := univ \ allowed
  have hBad : bad.card ≤ 3 * m := common_liveShiftRows_deletions rows columns (a i) (a j) hRows hCols
  have hPoint (x : G) : liveMoveMask rows columns a μ load i j x ≤
      (if x ∈ bad then (1 : ℝ) else 0) + (2 * load i x / μ i) := by
    by_cases hx : x ∈ allowed
    · have hn : x ∉ bad := fun hm => (mem_sdiff.mp hm).2 hx
      simp [liveMoveMask, allowed, hx, hn]
    · have hb : x ∈ bad := mem_sdiff.mpr ⟨mem_univ _, hx⟩
      have hp : 0 ≤ 2 * load i x / μ i := div_nonneg (mul_nonneg zero_le_two (hLoad x)) hμ
      change (if x ∈ allowed then _ else _) ≤ _
      simp [hx, hb, hp]
  have hScore : 2 * (∑ x, load i x) / μ i ≤ 2 * (m : ℝ) * W := by
    by_cases he : μ i = 0
    · rw [he, div_zero]
      positivity
    · have hp : 0 < μ i := lt_of_le_of_ne hμ (Ne.symm he)
      exact (div_le_iff₀ hp).mpr (by linarith [mul_le_mul_of_nonneg_left hTotal zero_le_two])
  have hCount : (∑ x : G, if x ∈ bad then (1 : ℝ) else 0) = bad.card := by
    rw [← sum_filter, show univ.filter (fun x => x ∈ bad) = bad by ext; simp]
    simp
  refine (sum_le_sum (fun x _ => hPoint x)).trans ?_
  simp only [sum_add_distrib, hCount, ← sum_div, ← mul_sum]
  have hBad' : (bad.card : ℝ) ≤ 3 * (m : ℝ) := by exact_mod_cast hBad
  exact add_le_add hBad' hScore

noncomputable def liveMove (rows columns : Finset G) (a : I → G) (μ : I → ℝ)
    (load : I → G → ℝ) (R : ℕ) (i j : I) (x : G) : ℝ :=
  taperMultiplier R (liveMoveMask rows columns a μ load i j) (a i - a j) x

theorem liveMove_taper_mean_le (rows columns : Finset G) (a : I → G) (μ : I → ℝ) (load : I → G → ℝ)
    {R m : ℕ} {W : ℝ} (hR : 0 < R) (hW : 0 ≤ W)
    (hμ : ∀ i, 0 ≤ μ i) (hLoad : ∀ i x, 0 ≤ load i x) (hCap : ∀ i x, load i x ≤ μ i / 4)
    (hTotal : ∀ i, ∑ x, load i x ≤ m * W * μ i)
    (hRows : Fintype.card G - rows.card ≤ m) (hCols : Fintype.card G - columns.card ≤ m) (i j : I) :
    taperMean R (liveMoveMask rows columns a μ load i j) (a i - a j) ≤
      (2 * (R : ℝ) + 1) * (3 * (m : ℝ) + 2 * m * W) / (Fintype.card G : ℝ) := by
  unfold taperMean
  apply div_le_div_of_nonneg_right _ (by positivity)
  have hMask (y : G) := liveMoveMask_bounds rows columns a μ load i j y (hμ i) (hLoad i y) (hCap i y)
  exact (taper_sum_le hR hMask (a i - a j)).trans
    (mul_le_mul_of_nonneg_left (liveMoveMask_sum rows columns a μ load i j hW (hμ i)
      (hLoad i) (hTotal i) hRows hCols) (by positivity))

theorem liveMove_spec (rows columns : Finset G) (a : I → G) (μ : I → ℝ) (load : I → G → ℝ)
    {R : ℕ} {η : ℝ} (hR : 0 < R) (hη : 0 ≤ η) (hHalf : η ≤ 1 / 2)
    (i j : I) (x : G) (hμ : 0 ≤ μ i) (hLoad : ∀ y, 0 ≤ load i y) (hCap : ∀ y, load i y ≤ μ i / 4)
    (hMean : taperMean R (liveMoveMask rows columns a μ load i j) (a i - a j) ≤ η) :
    (∑ y, liveMove rows columns a μ load R i j y) = (Fintype.card G : ℝ) ∧
      0 ≤ liveMove rows columns a μ load R i j x ∧
      (x ∉ liveShiftRows rows columns (a i) ∩ liveShiftRows rows columns (a j) →
        liveMove rows columns a μ load R i j x = 0) ∧
      (x ∈ liveShiftRows rows columns (a i) →
        μ i * liveMove rows columns a μ load R i j x ≤ μ i * (1 + 2 * η) - 2 * load i x) ∧
      |liveMove rows columns a μ load R i j (x + (a i - a j)) - liveMove rows columns a μ load R i j x| ≤
        2 / (R : ℝ) := by
  let h := liveMoveMask rows columns a μ load i j
  let d := a i - a j
  let q := taperMean R h d
  let g := liveMove rows columns a μ load R i j
  have hMask (y : G) := liveMoveMask_bounds rows columns a μ load i j y hμ (hLoad y) (hCap y)
  have hq : q ≤ η := hMean
  have hqHalf : q ≤ 1 / 2 := hq.trans hHalf
  have hqOne : q < 1 := by linarith
  obtain ⟨hg, hZero, hUpper, hDiff⟩ := taperMultiplier_bounds hR hMask d x hqOne
  have hZero' (hx : x ∉ liveShiftRows rows columns (a i) ∩ liveShiftRows rows columns (a j)) :
      g x = 0 := hZero (by simp [liveMoveMask, hx])
  refine ⟨taperMultiplier_sum hqOne, hg, hZero', ?_, ?_⟩
  · intro hx
    by_cases hj : x ∈ liveShiftRows rows columns (a j)
    · have hReserve := liveMoveMask_load rows columns a μ load i j x (mem_inter.mpr ⟨hx, hj⟩)
        (hLoad x) (hCap x)
      have hAux : q / (1 - q) ≤ 2 * η := by
        apply (div_le_iff₀ (sub_pos.mpr hqOne)).mpr
        have hb := mul_le_mul_of_nonneg_left hqHalf (show 0 ≤ 2 * η by positivity)
        linarith
      have hG : g x ≤ 1 - h x + 2 * η := hUpper.trans (add_le_add le_rfl hAux)
      have hProd := mul_le_mul_of_nonneg_left hG hμ
      change μ i * h x = _ at hReserve
      change μ i * g x ≤ _
      linarith
    · have hn : x ∉ liveShiftRows rows columns (a i) ∩ liveShiftRows rows columns (a j) :=
        fun hm => hj (mem_inter.mp hm).2
      change μ i * g x ≤ _
      rw [hZero' hn, mul_zero]
      nlinarith [hCap x, hμ, mul_nonneg hμ hη]
  · apply hDiff.trans
    apply (div_le_iff₀ (sub_pos.mpr hqOne)).mpr
    have hb := mul_le_mul_of_nonneg_left hqHalf (by positivity : 0 ≤ 2 / (R : ℝ))
    have he : (2 : ℝ) / R = 2 * (1 / (R : ℝ)) := by ring
    rw [he] at hb ⊢
    linarith

end HarmoniousTrees.Compact
