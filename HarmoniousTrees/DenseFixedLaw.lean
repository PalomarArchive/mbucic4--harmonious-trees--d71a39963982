module

public import HarmoniousTrees.DenseMatching

@[expose] public section

open Finset
open Filter
open scoped BigOperators symmDiff Topology

namespace HarmoniousTrees.DenseExact

noncomputable section

private def blockColor {G : Type*} {N : ℕ} (π : Fin N ≃ G)
    (x y z w : ℕ) (a : G) : Fin 5 :=
  let i := (π.symm a).val
  if i < x then 1 else if i < x + y then 2 else if i < x + y + z then 3
    else if i < x + y + z + w then 4 else 0

private theorem mem_block_iff {G : Type*} [Fintype G] [DecidableEq G] {N : ℕ}
    (π : Fin N ≃ G) (lo hi : ℕ) (a : G) :
    a ∈ block π lo hi ↔ lo ≤ (π.symm a).val ∧ (π.symm a).val < hi := by
  simp only [block, permutationPrefix, Finset.mem_sdiff, Finset.mem_filter, Finset.mem_univ, true_and]
  omega

private theorem blockColor_fibers {G : Type*} [Fintype G] [DecidableEq G] {N : ℕ}
    (π : Fin N ≃ G) (x y z w : ℕ) (i : Fin 5) :
    univ.filter (fun a => blockColor π x y z w a = i) =
      ![block π (x + y + z + w) N, block π 0 x, block π x (x + y),
        block π (x + y) (x + y + z), block π (x + y + z) (x + y + z + w)] i := by
  ext a
  have hi := (π.symm a).isLt
  fin_cases i
  · change (a ∈ univ.filter (fun a => blockColor π x y z w a = 0)) ↔ a ∈ block π (x+y+z+w) N
    rw [Finset.mem_filter]
    simp only [mem_univ, true_and, mem_block_iff, blockColor]
    split_ifs <;> simp_all <;> omega
  · change (a ∈ univ.filter (fun a => blockColor π x y z w a = 1)) ↔ a ∈ block π 0 x
    rw [Finset.mem_filter]
    simp only [mem_univ, true_and, mem_block_iff, blockColor]
    split_ifs <;> simp_all
  · change (a ∈ univ.filter (fun a => blockColor π x y z w a = 2)) ↔ a ∈ block π x (x+y)
    rw [Finset.mem_filter]
    simp only [mem_univ, true_and, mem_block_iff, blockColor]
    split_ifs <;> simp_all
  · change (a ∈ univ.filter (fun a => blockColor π x y z w a = 3)) ↔ a ∈ block π (x+y) (x+y+z)
    rw [Finset.mem_filter]
    simp only [mem_univ, true_and, mem_block_iff, blockColor]
    split_ifs <;> simp_all <;> omega
  · change (a ∈ univ.filter (fun a => blockColor π x y z w a = 4)) ↔ a ∈ block π (x+y+z) (x+y+z+w)
    rw [Finset.mem_filter]
    simp only [mem_univ, true_and, mem_block_iff, blockColor]
    split_ifs <;> simp_all <;> omega

private theorem blockColor_histogram {G : Type*} [Fintype G] [DecidableEq G] {N : ℕ}
    (π : Fin N ≃ G) (x y z w : ℕ) (h : x + y + z + w ≤ N) (i : Fin 5) :
    histogram (blockColor π x y z w) i = ![N - (x + y + z + w), x, y, z, w] i := by
  rw [histogram, blockColor_fibers]
  fin_cases i
  · change (block π (x+y+z+w) N).card = N - (x+y+z+w)
    rw [block_card π h le_rfl]
  · change (block π 0 x).card = x
    rw [block_card π (by omega) (by omega), Nat.sub_zero]
  · change (block π x (x+y)).card = y
    rw [block_card π (by omega) (by omega)]
    omega
  · change (block π (x+y) (x+y+z)).card = z
    rw [block_card π (by omega) (by omega)]
    omega
  · change (block π (x+y+z) (x+y+z+w)).card = w
    rw [block_card π (by omega) (by omega)]
    omega

private theorem histogram_sum {G C : Type*} [Fintype G] [Fintype C] [DecidableEq C] (c : G → C) :
    (∑ i, histogram c i) = Fintype.card G := by
  classical
  unfold histogram
  rw [Finset.sum_card_fiberwise_eq_card_filter]
  simp

private theorem blockColor_trans {G : Type*} {N : ℕ} (π : Fin N ≃ G) (σ : Equiv.Perm G)
    (x y z w : ℕ) : blockColor π x y z w ∘ σ = blockColor (π.trans σ.symm) x y z w := rfl

private theorem every_coloring_has_blocks {G : Type*} [Fintype G] [DecidableEq G] {N : ℕ}
    (π : Fin N ≃ G) (c : G → Fin 5) : ∃ σ : Fin N ≃ G,
      c = blockColor σ (histogram c 1) (histogram c 2) (histogram c 3) (histogram c 4) := by
  have h := histogram_sum c
  rw [← Fintype.card_congr π, Fintype.card_fin] at h
  rw [Fin.sum_univ_succ, Fin.sum_univ_four] at h
  let x := histogram c 1
  let y := histogram c 2
  let z := histogram c 3
  let w := histogram c 4
  change histogram c 0 + (x + y + z + w) = N at h
  have hSize : x + y + z + w ≤ N := by omega
  have hEq (i : Fin 5) : histogram (blockColor π x y z w) i = histogram c i := by
    rw [blockColor_histogram π x y z w hSize]
    fin_cases i
    · change N - (x+y+z+w) = histogram c 0
      omega
    all_goals rfl
  obtain ⟨σ, hσ⟩ := permutation_of_histogram (blockColor π x y z w) c hEq
  refine ⟨π.trans σ, ?_⟩
  funext a
  change c a = blockColor π x y z w (σ.symm a)
  simpa only [Equiv.apply_symm_apply] using hσ (σ.symm a)

def secondTriple {G : Type*} [Fintype G] [DecidableEq G] (c : G → Fin 5) : Triple G :=
  fun i => sampledSet (secondContains i) c

private theorem secondTriple_blocks {G : Type*} [Fintype G] [DecidableEq G] {N : ℕ}
    (π : Fin N ≃ G) (x y z w : ℕ) :
    secondTriple (blockColor π x y z w) = secondBlocks π x y z w := by
  classical
  funext i
  ext a
  have h1 : a ∈ block π 0 x ↔ blockColor π x y z w a = 1 := by
    have hf := blockColor_fibers π x y z w 1
    change univ.filter (fun a => blockColor π x y z w a = 1) = block π 0 x at hf
    rw [← hf, Finset.mem_filter]
    simp
  have h2 : a ∈ block π x (x+y) ↔ blockColor π x y z w a = 2 := by
    have hf := blockColor_fibers π x y z w 2
    change univ.filter (fun a => blockColor π x y z w a = 2) = block π x (x+y) at hf
    rw [← hf, Finset.mem_filter]
    simp
  have h3 : a ∈ block π (x+y) (x+y+z) ↔ blockColor π x y z w a = 3 := by
    have hf := blockColor_fibers π x y z w 3
    change univ.filter (fun a => blockColor π x y z w a = 3) = block π (x+y) (x+y+z) at hf
    rw [← hf, Finset.mem_filter]
    simp
  have h4 : a ∈ block π (x+y+z) (x+y+z+w) ↔ blockColor π x y z w a = 4 := by
    have hf := blockColor_fibers π x y z w 4
    change univ.filter (fun a => blockColor π x y z w a = 4) = block π (x+y+z) (x+y+z+w) at hf
    rw [← hf, Finset.mem_filter]
    simp
  fin_cases i
  · change a ∈ sampledSet (secondContains 0) (blockColor π x y z w) ↔ a ∈ block π 0 x
    rw [h1, sampledSet, Finset.mem_filter]
    simp [secondContains]
  · change a ∈ sampledSet (secondContains 1) (blockColor π x y z w) ↔
      a ∈ block π x (x+y) ∪ block π (x+y+z) (x+y+z+w)
    rw [mem_union, h2, h4, sampledSet, Finset.mem_filter]
    simp [secondContains]
  · change a ∈ sampledSet (secondContains 2) (blockColor π x y z w) ↔
      a ∈ block π (x+y) (x+y+z) ∪ block π (x+y+z) (x+y+z+w)
    rw [mem_union, h3, h4, sampledSet, Finset.mem_filter]
    simp [secondContains]

/-- The joint law couples the four-block product sample to uniform prescribed
interval lengths and keeps the cost of every resize explicit. -/
def SecondResizeCoupling {G : Type*} [Fintype G] [DecidableEq G] {N : ℕ}
    (π : Fin N ≃ G) (μ : FiniteLaw (Fin 5)) (h : ℕ) : Prop :=
    ∃ joint : FiniteLaw ((G → Fin 5) × (G → Fin 5)),
      (∀ P : (G → Fin 5) → Prop, joint.probability (fun y => P y.1) =
        (FiniteLaw.product (fun _ : G => μ)).probability P) ∧
      (∀ P : Triple G → Prop, joint.probability (fun y => P (secondTriple y.2)) =
        (FiniteLaw.uniform (Equiv.Perm G)).probability
          (fun σ => P (secondBlocks (π.trans σ.symm) (2 * h) h h h))) ∧
      (∀ y, 0 < joint.weight y → ∀ e : ℕ,
        max (histogram y.1 1) (2 * h) - min (histogram y.1 1) (2 * h) ≤ e →
        max (histogram y.1 2) h - min (histogram y.1 2) h ≤ e →
        max (histogram y.1 3) h - min (histogram y.1 3) h ≤ e →
        max (histogram y.1 4) h - min (histogram y.1 4) h ≤ e →
        differenceSize (secondTriple y.1) (secondTriple y.2) ≤ 23 * e)

theorem second_fixed_size_coupling {G : Type*} [Fintype G] [DecidableEq G] {N : ℕ}
    (π : Fin N ≃ G) (μ : FiniteLaw (Fin 5)) {h : ℕ} (hSize : 5 * h ≤ N) :
    SecondResizeCoupling π μ h := by
  classical
  choose order hOrder using every_coloring_has_blocks π
  let resize (c : G → Fin 5) := blockColor (order c) (2 * h) h h h
  let fixed := blockColor π (2 * h) h h h
  have hCounts (c : G → Fin 5) (i : Fin 5) : histogram (resize c) i = histogram fixed i := by
    dsimp only [resize, fixed]
    rw [blockColor_histogram _ _ _ _ _ (by omega), blockColor_histogram _ _ _ _ _ (by omega)]
  obtain ⟨joint, hProduct, hFixed, hSupport⟩ := resize_coloring_coupling μ fixed resize hCounts
  refine ⟨joint, hProduct, ?_, ?_⟩
  · intro P
    rw [hFixed (fun c => P (secondTriple c))]
    simp only [fixed, blockColor_trans, secondTriple_blocks]
  · intro y hy e hx hy' hz hw
    obtain ⟨c, σ, hFirst, hSecond⟩ := hSupport y hy
    rw [hFirst, histogram_permute] at hx hy' hz hw
    have hComp := congrArg (fun f : G → Fin 5 => f ∘ σ) (hOrder c)
    rw [blockColor_trans] at hComp
    have hFirstBlocks : secondTriple y.1 =
        secondBlocks ((order c).trans σ.symm) (histogram c 1) (histogram c 2)
          (histogram c 3) (histogram c 4) := by
      rw [hFirst, hComp, secondTriple_blocks]
    rw [hFirstBlocks, hSecond]
    simp only [resize, blockColor_trans, secondTriple_blocks]
    exact second_blocks_resize _ hx hy' hz hw

theorem FiniteLaw.probability_mono_support {Ω : Type*} [Fintype Ω]
    (μ : FiniteLaw Ω) {A B : Ω → Prop} (h : ∀ x, 0 < μ.weight x → A x → B x) :
    μ.probability A ≤ μ.probability B := by
  classical
  unfold FiniteLaw.probability
  apply sum_le_sum
  intro x _
  by_cases hPos : 0 < μ.weight x
  · by_cases hA : A x
    · simp [hA, h x hPos hA]
    · by_cases hB : B x <;> simp [hA, hB, μ.nonnegative x]
  · have hZero := le_antisymm (le_of_not_gt hPos) (μ.nonnegative x)
    simp [hZero]

def LargeBlockError {G : Type*} [Fintype G] (c : G → Fin 5) (m h e : ℕ) : Prop :=
  (e < max (histogram c 1) m - min (histogram c 1) m ∨
    e < max (histogram c 2) h - min (histogram c 2) h) ∨
    (e < max (histogram c 3) h - min (histogram c 3) h ∨
      e < max (histogram c 4) h - min (histogram c 4) h)

theorem second_fixed_failure_bound {G : Type*} [Fintype G] [DecidableEq G] [AddCommGroup G]
    {N : ℕ} (π : Fin N ≃ G) (μ : FiniteLaw (Fin 5)) {h e : ℕ} (hSize : 5 * h ≤ N)
    {r r' : ℝ} (hSlack : (23 * e : ℝ) + r' ≤ r) :
    (FiniteLaw.uniform (Equiv.Perm G)).probability
        (fun σ => ¬ Robust (flipThird (secondBlocks (π.trans σ.symm) (2*h) h h h)) r') ≤
      (FiniteLaw.product (fun _ : G => μ)).probability (fun c => ¬ Robust (flipThird (secondTriple c)) r) +
      (FiniteLaw.product (fun _ : G => μ)).probability (fun c => LargeBlockError c (2*h) h e) := by
  classical
  obtain ⟨joint, hProduct, hFixed, hCost⟩ := second_fixed_size_coupling π μ hSize
  rw [← hFixed (fun R => ¬ Robust (flipThird R) r')]
  rw [← hProduct (fun c => ¬ Robust (flipThird (secondTriple c)) r)]
  rw [← hProduct (fun c => LargeBlockError c (2*h) h e)]
  refine (coupled_robustness_failure joint (fun y => flipThird (secondTriple y.1))
    (fun y => flipThird (secondTriple y.2)) r r').trans ?_
  apply add_le_add_right
  apply FiniteLaw.probability_mono_support joint
  intro y hPos hTooFar
  by_contra hBlock
  simp only [LargeBlockError, not_or, not_lt] at hBlock
  have hBound : (differenceSize (secondTriple y.1) (secondTriple y.2) : ℝ) ≤ 23 * e := by
    exact_mod_cast hCost y hPos e hBlock.1.1 hBlock.1.2 hBlock.2.1 hBlock.2.2
  have hContra := (add_le_add_left hBound r').trans hSlack
  exact (not_lt.mpr hContra) (by simpa only [differenceSize_flipThird] using hTooFar)

theorem nat_distance_cast (a b : ℕ) :
    ((max a b - min a b : ℕ) : ℝ) = |(a : ℝ) - (b : ℝ)| := by
  rcases le_total a b with h | h
  · rw [max_eq_right h, min_eq_left h, Nat.cast_sub h, abs_of_nonpos]
    · ring
    · exact sub_nonpos.mpr (by exact_mod_cast h)
  · rw [max_eq_left h, min_eq_right h, Nat.cast_sub h, abs_of_nonneg]
    exact sub_nonneg.mpr (by exact_mod_cast h)

private theorem histogram_log_tail {G C : Type*} [Fintype G] [Fintype C] [DecidableEq G]
    [dC : DecidableEq C] [Nonempty G] (μ : FiniteLaw C) (i : C) (a e : ℕ)
    (hMean : (Fintype.card G : ℝ) * μ.weight i = a)
    (hError : Real.sqrt (Fintype.card G : ℝ) * Real.log (Fintype.card G : ℝ) < (e : ℝ) + 1) :
    (FiniteLaw.product (fun _ : G => μ)).probability
        (fun c => e < max (histogram c i) a - min (histogram c i) a) ≤
      2 * Real.exp (-(Real.log (Fintype.card G : ℝ)) ^ 2 / 4) := by
  classical
  have hP : μ.weight i ≤ 1 := by
    rw [← μ.total]
    exact Finset.single_le_sum (fun x _ => μ.nonnegative x) (mem_univ i)
  have h := sampledSet_logarithmic_tail (G := G) μ (fun c => c = i) (μ.nonnegative i) hP
    (FiniteLaw.probability_atom μ i)
  apply le_trans _ h
  apply FiniteLaw.probability_mono
  intro c hc
  have hSet : (sampledSet (fun c => c = i) c).card = histogram c i := by
    unfold sampledSet histogram
    exact congrArg Finset.card (@Finset.filter_congr_decidable G univ
      (fun g => c g = i) (fun g => Classical.propDecidable (c g = i)) (fun g => dC (c g) i))
  rw [hMean, hSet, ← nat_distance_cast]
  have hNat : e + 1 ≤ max (histogram c i) a - min (histogram c i) a := hc
  exact hError.le.trans (by exact_mod_cast hNat)

theorem second_count_tail {G : Type*} [Fintype G] [DecidableEq G] [Nonempty G]
    (p : ℝ) (hp : 0 ≤ p) (hp' : p ≤ 1 / 4) (h e : ℕ)
    (hMean : (Fintype.card G : ℝ) * p = (2 * h : ℕ))
    (hError : Real.sqrt (Fintype.card G : ℝ) * Real.log (Fintype.card G : ℝ) < (e : ℝ) + 1) :
    (FiniteLaw.product (fun _ : G => secondLaw p hp hp')).probability
        (fun c => LargeBlockError c (2*h) h e) ≤
      8 * Real.exp (-(Real.log (Fintype.card G : ℝ)) ^ 2 / 4) := by
  let μ := secondLaw p hp hp'
  let law := FiniteLaw.product (fun _ : G => μ)
  let N : ℝ := Fintype.card G
  let E (i : Fin 5) (a : ℕ) (c : G → Fin 5) := e < max (histogram c i) a - min (histogram c i) a
  have hHalf : N * (p / 2) = h := by
    have hEq : N * p = 2 * (h : ℝ) := by exact_mod_cast hMean
    linarith [show N * p = (N * (p / 2)) * 2 by ring]
  have h1 := histogram_log_tail (G := G) μ 1 (2*h) e (by simpa [μ, secondLaw, secondWeight] using hMean) hError
  have h2 := histogram_log_tail (G := G) μ 2 h e (by simpa [μ, N, secondLaw, secondWeight] using hHalf) hError
  have h3 := histogram_log_tail (G := G) μ 3 h e (by simpa [μ, N, secondLaw, secondWeight] using hHalf) hError
  have h4 := histogram_log_tail (G := G) μ 4 h e (by simpa [μ, N, secondLaw, secondWeight] using hHalf) hError
  have hUnion := (law.probability_or_le (fun c => E 1 (2*h) c ∨ E 2 h c)
    (fun c => E 3 h c ∨ E 4 h c)).trans
      (add_le_add (law.probability_or_le (E 1 (2*h)) (E 2 h)) (law.probability_or_le (E 3 h) (E 4 h)))
  exact hUnion.trans ((add_le_add (add_le_add h1 h2) (add_le_add h3 h4)).trans_eq (by ring))

theorem second_fixed_size_concentration {G : Type*} [Fintype G] [DecidableEq G] [Nonempty G]
    [AddCommGroup G] {N : ℕ} (π : Fin N ≃ G) (p : ℝ) (hp : 0 ≤ p) (hp' : p ≤ 1 / 4)
    {h e : ℕ} (hSize : 5 * h ≤ N) (hMean : (Fintype.card G : ℝ) * p = (2 * h : ℕ))
    (hError : Real.sqrt (Fintype.card G : ℝ) * Real.log (Fintype.card G : ℝ) < (e : ℝ) + 1)
    {r r' : ℝ} (hSlack : (23 * e : ℝ) + r' ≤ r) :
    (FiniteLaw.uniform (Equiv.Perm G)).probability
        (fun σ => ¬ RobustSumMatching (secondBlocks (π.trans σ.symm) (2*h) h h h) r') ≤
      (FiniteLaw.product (fun _ : G => secondLaw p hp hp')).probability
        (fun c => ¬ Robust (flipThird (secondTriple c)) r) +
      8 * Real.exp (-(Real.log (Fintype.card G : ℝ)) ^ 2 / 4) := by
  simp_rw [← robust_sum_matching_flip]
  exact (second_fixed_failure_bound π (secondLaw p hp hp') hSize hSlack).trans
    (add_le_add_right (second_count_tail p hp hp' h e hMean hError) _)

theorem logarithmic_count_error_vanishes :
    Tendsto (fun n : ℕ => 8 * Real.exp (-(Real.log ((n : ℝ) + 1)) ^ 2 / 4)) atTop (𝓝 0) := by
  have hN : Tendsto (fun n : ℕ => (n : ℝ) + 1) atTop atTop :=
    tendsto_atTop_mono (fun _ => by linarith) tendsto_natCast_atTop_atTop
  have hLog := Real.tendsto_log_atTop.comp hN
  have hPow := hLog.atTop_pow₀ (show (2 : ℕ) ≠ 0 by decide)
  have hTail := Real.tendsto_exp_atBot.comp (hPow.atTop_mul_const_of_neg (show (-1/4 : ℝ) < 0 by norm_num))
  convert tendsto_const_nhds.mul hTail using 1
  · funext n
    simp only [Function.comp_apply]
    congr 2
    ring
  · simp

theorem second_fixed_size_of_cyclic43 (hHP : CyclicRandomHallPaige43)
    (p r : ℕ → ℝ) (h e : ℕ → ℕ) (hPos : ∀ n, 0 < p n) (hSmall : ∀ n, p n ≤ 1 / 4)
    (hThreshold : ∀ᶠ n : ℕ in atTop, ((n + 1 : ℕ) : ℝ) ^ (-(1 / 10 ^ 101 : ℝ)) ≤ (p n)^2 / 4)
    (hSize : ∀ᶠ n : ℕ in atTop, 5 * h n ≤ n + 1)
    (hMean : ∀ᶠ n : ℕ in atTop, ((n + 1 : ℕ) : ℝ) * p n = (2 * h n : ℕ))
    (hError : ∀ᶠ n : ℕ in atTop,
      Real.sqrt ((n + 1 : ℕ) : ℝ) * Real.log ((n + 1 : ℕ) : ℝ) < (e n : ℝ) + 1)
    (hSlack : ∀ᶠ n : ℕ in atTop, (23 * e n : ℝ) + r n ≤ hpRadius (n + 1) ((p n)^2 / 4)) :
    Tendsto (fun n => (FiniteLaw.uniform (Equiv.Perm (ZMod (n + 1)))).probability
      (fun σ => RobustSumMatching
        (secondBlocks (((ZMod.finEquiv (n+1)).toEquiv).trans σ.symm) (2 * h n) (h n) (h n) (h n)) (r n)))
      atTop (𝓝 1) := by
  let μ (n : ℕ) := FiniteLaw.product (fun _ : ZMod (n + 1) => secondLaw (p n) (hPos n).le (hSmall n))
  let fixed (n : ℕ) := (FiniteLaw.uniform (Equiv.Perm (ZMod (n + 1)))).probability
    (fun σ => ¬ RobustSumMatching
      (secondBlocks (((ZMod.finEquiv (n+1)).toEquiv).trans σ.symm) (2 * h n) (h n) (h n) (h n)) (r n))
  let failed (n : ℕ) := (μ n).probability
    (fun c => ¬ Robust (flipThird (secondTriple c)) (hpRadius (n + 1) ((p n)^2 / 4)))
  have hSuccess := second_product_robust_of_cyclic43 hHP p hPos hSmall hThreshold
  have hOne : Tendsto (fun _ : ℕ => (1 : ℝ)) atTop (𝓝 1) := tendsto_const_nhds
  have hFailed : Tendsto failed atTop (𝓝 0) := by
    convert hOne.sub hSuccess using 1
    · funext n
      dsimp only [failed]
      rw [FiniteLaw.probability_not]
      rfl
    · simp
  have hSum := hFailed.add logarithmic_count_error_vanishes
  have hUpper : ∀ᶠ n in atTop, fixed n ≤ failed n + 8 * Real.exp (-(Real.log ((n : ℝ) + 1)) ^ 2 / 4) := by
    filter_upwards [hSize, hMean, hError, hSlack] with n hN hM hE hR
    have hCard : Fintype.card (ZMod (n + 1)) = n + 1 := ZMod.card _
    have hBound := second_fixed_size_concentration (((ZMod.finEquiv (n+1)).toEquiv))
      (p n) (hPos n).le (hSmall n) hN (by rwa [hCard]) (by rwa [hCard]) hR
    simpa only [fixed, failed, μ, hCard, Nat.cast_add, Nat.cast_one] using hBound
  have hFixed : Tendsto fixed atTop (𝓝 0) :=
    tendsto_of_tendsto_of_tendsto_of_le_of_le' tendsto_const_nhds
      (by simpa only [add_zero] using hSum)
      (Eventually.of_forall (fun _ => FiniteLaw.probability_nonnegative _ _)) hUpper
  simpa only [fixed, FiniteLaw.probability_not, sub_sub_cancel, sub_zero] using hOne.sub hFixed

end

end HarmoniousTrees.DenseExact
