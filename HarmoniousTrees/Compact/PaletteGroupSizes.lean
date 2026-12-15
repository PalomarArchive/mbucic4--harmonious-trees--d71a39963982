module

public import HarmoniousTrees.Compact.PaletteGroupModel
public import HarmoniousTrees.Compact.PaletteTreeLabel
public import HarmoniousTrees.Compact.PaletteActiveLeaves
public import HarmoniousTrees.Compact.PaletteGroups

@[expose] public section

/-! Numerical and graph-size consequences of a large sorted quota. -/

namespace HarmoniousTrees.Compact

open Finset DenseExact ActiveMass

variable {n D m p : ℕ}

theorem palette_group_weight {I : Type*} [Fintype I] [DecidableEq I]
    [Nonempty (Fin D)] [Nonempty (Fin m)]
    (slot : Fin D × Fin m × Fin 4 ↪ I) (hp : 0 < p) (hSize : p ≤ 16 * (4 * D * m)) :
    (∀ t, (FiniteLaw.uniform (Fin D × Fin m × Fin 4)).weight t ≤ 16 / (p : ℝ)) ∧
    (∀ i, (palettePathTypeLaw slot).weight i ≤ 16 / (p : ℝ)) := by
  have hD : 0 < D := by simpa using Fintype.card_pos (α := Fin D)
  have hm : 0 < m := by simpa using Fintype.card_pos (α := Fin m)
  have h : 1 / (4 * (D : ℝ) * m) ≤ 16 / (p : ℝ) := by
    rw [div_le_div_iff₀ (by positivity) (by positivity),one_mul]
    exact_mod_cast hSize
  constructor
  · intro t
    refine le_trans (le_of_eq ?_) h
    simp only [FiniteLaw.uniform,Fintype.card_prod,Fintype.card_fin,Nat.cast_mul,Nat.cast_ofNat,one_div]
    ring
  · intro i
    rw [palettePathTypeLaw_weight]
    split
    · exact h
    · positivity

theorem palette_uniform_group_weight [Nonempty (Fin D)] [Nonempty (Fin m)]
    (hp : 0 < p) (hSize : p ≤ 16 * (4 * D * m)) :
    ∀ t, (FiniteLaw.uniform (Fin D × Fin m × Fin 4)).weight t ≤ 16 / (p : ℝ) :=
  (palette_group_weight (Function.Embedding.refl (Fin D × Fin m × Fin 4)) hp hSize).1

theorem palette_core_large_of_quota (T : SimpleGraph (Fin n)) [DecidableRel T.Adj]
    [Fintype (skeletonVertices T)] (hT : T.Connected) (hn : 3 ≤ n)
    {w : ℝ} (hw : 1 ≤ w) (hSparse : ((nonleaves T).card : ℝ) ≤ n / w ^ 100)
    {j : ℕ} (hFlat : (n : ℝ) / w ≤ ((j + 1 : ℕ) : ℝ) * SortedQuotas.raw T j) :
    j + 1 ≤ (nonleaves T).card := by
  obtain ⟨e,_⟩ := exists_first_palette_parents T hT hn hw hSparse hFlat
  have h := Fintype.card_le_of_injective e e.injective
  rw [Fintype.card_fin,← Nat.card_eq_fintype_card] at h
  change j + 1 ≤ (skeletonVertices T).ncard at h
  rwa [skeleton_eq_nonleaves T hT (by omega : 2 ≤ n),Set.ncard_coe_finset] at h

theorem palette_labelling_space (T : SimpleGraph (Fin n)) (hT : T.Connected) (hn : 4160 ≤ n)
    {w : ℝ} (hw : 2 ≤ w) (hSparse : ((nonleaves T).card : ℝ) ≤ n / w ^ 100) :
    2 * (36 * (nonleaves T).card + 1040) ≤ n ∧ 4 * (univ \ palettePending T w).card + 2 ≤ n := by
  have hw' : 1 ≤ w := by linarith
  have hs := palettePrelabelSites_card_le T hT (by omega) hw' hSparse
  have h₁ := palette_batch_size_budget hn hw hs
  have h₂ : ((nonleaves T).card : ℝ) ≤ 2 * (n : ℝ) / w ^ 36 := by
    have hw₀ := zero_lt_one.trans_le hw'
    refine hSparse.trans (le_trans ?_ (div_le_div_of_nonneg_left (by positivity : 0 ≤ 2 * (n : ℝ))
      (pow_pos hw₀ 36) (pow_le_pow_right₀ hw' (by decide : 36 ≤ 100))))
    exact div_le_div_of_nonneg_right (by linarith [Nat.cast_nonneg (α := ℝ) n]) (by positivity)
  have h₃ := palette_batch_size_budget hn hw h₂
  omega

end HarmoniousTrees.Compact
