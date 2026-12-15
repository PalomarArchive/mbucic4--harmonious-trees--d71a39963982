module

public import HarmoniousTrees.Compact.QuotaBound

@[expose] public section

/-! The active quota and preliminary labelling bounds for the compact flat-quota case. -/

namespace HarmoniousTrees.Compact

open Finset SortedQuotas ActiveMass

set_option maxRecDepth 8192

variable {n : ℕ}

noncomputable def paletteActive (G : SimpleGraph (Fin n)) (w : ℝ) : Finset ℕ :=
  (range n).filter (fun i => w ^ 64 ≤ (raw G i : ℝ))

theorem prefix_paletteActive (G : SimpleGraph (Fin n)) (hG : G.Connected) (hn : 3 ≤ n)
    {w : ℝ} (hw : 1 ≤ w) (hSparse : ((nonleaves G).card : ℝ) ≤ n / w ^ 100)
    {j : ℕ} (hFlat : (n : ℝ) / w ≤ ((j + 1 : ℕ) : ℝ) * raw G j) :
    j + 1 ≤ (nonleaves G).card ∧ range (j + 1) ⊆ paletteActive G w := by
  classical
  have hwPos : 0 < w := zero_lt_one.trans_le hw
  have hN : 0 < (n : ℝ) := Nat.cast_pos.mpr (by omega)
  have hPos : 0 < raw G j := by
    by_contra! h
    have h0 : raw G j = 0 := Nat.le_zero.mp h
    simp only [h0, Nat.cast_zero, mul_zero] at hFlat
    exact (not_le_of_gt (div_pos hN hwPos)) hFlat
  have hj : j < n := by
    by_contra! h
    exact (Nat.ne_of_gt hPos) (raw_eq_zero G h)
  have hPrefix : range (j + 1) ⊆ positiveRanks G := by
    intro i hi
    have hLe : i ≤ j := Nat.le_of_lt_succ (mem_range.mp hi)
    exact mem_filter.mpr ⟨mem_range.mpr (hLe.trans_lt hj), hPos.trans_le (raw_antitone G hLe)⟩
  have hP : j + 1 ≤ (nonleaves G).card := by
    rw [← card_range (j + 1)]
    exact (card_le_card hPrefix).trans (card_positiveRanks_le G hG hn)
  refine ⟨hP, ?_⟩
  have hP' : ((j + 1 : ℕ) : ℝ) ≤ (n : ℝ) / w ^ 100 :=
    (by exact_mod_cast hP : ((j + 1 : ℕ) : ℝ) ≤ (nonleaves G).card).trans hSparse
  have hActive : w ^ 64 ≤ (raw G j : ℝ) := by
    by_contra! hSmall
    have hPow : (w ^ 64) * w ≤ w ^ 100 := by
      rw [← pow_succ]
      exact pow_le_pow_right₀ hw (show 65 ≤ 100 by decide)
    have hLt : ((j + 1 : ℕ) : ℝ) * ((raw G j : ℝ) * w) < ((j + 1 : ℕ) : ℝ) * w ^ 100 :=
      mul_lt_mul_of_pos_left ((mul_lt_mul_of_pos_right hSmall hwPos).trans_le hPow) (by positivity)
    have h₁ := (div_le_iff₀ hwPos).mp hFlat
    have h₂ := (le_div_iff₀ (pow_pos hwPos 100)).mp hP'
    rw [mul_assoc] at h₁
    exact (not_lt_of_ge h₁) (hLt.trans_le h₂)
  intro i hi
  have hLe : i ≤ j := Nat.le_of_lt_succ (mem_range.mp hi)
  refine mem_filter.mpr ⟨mem_range.mpr (hLe.trans_lt hj), hActive.trans ?_⟩
  exact_mod_cast raw_antitone G hLe

/-- Only the nonleaves and leaves below the activation threshold are labelled before reserving trades. -/
theorem palette_prelabel_count_le (G : SimpleGraph (Fin n)) (hG : G.Connected) (hn : 3 ≤ n)
    {w : ℝ} (hw : 1 ≤ w) (hSparse : ((nonleaves G).card : ℝ) ≤ n / w ^ 100) :
    (n : ℝ) - ∑ i ∈ paletteActive G w, (raw G i : ℝ) ≤ 2 * n / w ^ 36 := by
  classical
  let inactive := ((range n).filter (fun i => (raw G i : ℝ) < w ^ 64)).filter (fun i => 0 < raw G i)
  have hSmall : ∑ i ∈ inactive, (raw G i : ℝ) ≤ ((nonleaves G).card : ℝ) * w ^ 64 := by
    have hSub : inactive ⊆ positiveRanks G := fun i hi =>
      mem_filter.mpr ⟨(mem_filter.mp (mem_filter.mp hi).1).1, (mem_filter.mp hi).2⟩
    calc
      _ ≤ ∑ _i ∈ inactive, w ^ 64 := sum_le_sum (fun i hi => (mem_filter.mp (mem_filter.mp hi).1).2.le)
      _ = (inactive.card : ℝ) * w ^ 64 := by rw [sum_const, nsmul_eq_mul]
      _ ≤ _ := mul_le_mul_of_nonneg_right
        (by exact_mod_cast (card_le_card hSub).trans (card_positiveRanks_le G hG hn)) (by positivity)
  have hTotal : (∑ i ∈ range n, (raw G i : ℝ)) + (nonleaves G).card = n := by
    exact_mod_cast raw_sum_add_nonleaves G
  have hPartition := sum_filter_add_sum_filter_not (range n) (fun i => w ^ 64 ≤ (raw G i : ℝ))
    (fun i => (raw G i : ℝ))
  have hDropZeros : ∑ i ∈ inactive, (raw G i : ℝ) =
      ∑ i ∈ (range n).filter (fun i => ¬ w ^ 64 ≤ (raw G i : ℝ)), (raw G i : ℝ) := by
    unfold inactive
    rw [sum_filter]
    simp only [not_le]
    apply sum_congr rfl
    intro i _
    split_ifs with h
    · rfl
    · simp [Nat.le_zero.mp (le_of_not_gt h)]
  change (∑ i ∈ paletteActive G w, (raw G i : ℝ)) +
      (∑ i ∈ (range n).filter (fun i => ¬ w ^ 64 ≤ (raw G i : ℝ)), (raw G i : ℝ)) = _ at hPartition
  rw [← hDropZeros] at hPartition
  have hwPos : 0 < w := zero_lt_one.trans_le hw
  have hPower : 1 ≤ w ^ 64 := one_le_pow₀ hw
  have hBound : ((nonleaves G).card : ℝ) * w ^ 64 ≤ n / w ^ 36 := by
    apply (le_div_iff₀ (pow_pos hwPos 36)).mpr
    rw [mul_assoc, ← pow_add]
    exact (le_div_iff₀ (pow_pos hwPos 100)).mp hSparse
  have hAlone : ((nonleaves G).card : ℝ) ≤ n / w ^ 36 := by
    exact (le_mul_of_one_le_right (Nat.cast_nonneg _) hPower).trans hBound
  rw [show (2 * n : ℝ) / w ^ 36 = n / w ^ 36 + n / w ^ 36 by rw [← add_div]; ring]
  linarith [hPartition, hTotal, hBound, hSmall, hAlone]

end HarmoniousTrees.Compact
