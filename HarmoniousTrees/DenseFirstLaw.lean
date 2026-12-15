module

public import HarmoniousTrees.DenseFixedLaw

@[expose] public section

open Finset
open scoped BigOperators Topology

namespace HarmoniousTrees.DenseExact

noncomputable section

def exteriorLaw (p : ℝ) (hp : 0 ≤ p) (hp' : p ≤ 1 / 4) : FiniteLaw (Fin 3) where
  weight := exteriorWeight p
  nonnegative i := by
    unfold exteriorWeight
    split
    · linarith
    · exact hp
  total := by rw [Fin.sum_univ_three]; simp [exteriorWeight]; ring

def bernoulliLaw (p : ℝ) (hp : 0 ≤ p) (hp' : p ≤ 1 / 4) : FiniteLaw Bool where
  weight := bernoulliWeight p
  nonnegative b := by
    unfold bernoulliWeight
    split
    · exact hp
    · linarith
  total := by rw [Fintype.sum_bool]; simp [bernoulliWeight]

def mergeColoring {G C D : Type*} (x : (G → C) × (G → D)) (a : G) : C × D := (x.1 a, x.2 a)

theorem pair_product_to_pointwise {G C D : Type*} [Fintype G] [DecidableEq G]
    [Fintype C] [Fintype D] (μ : FiniteLaw C) (ν : FiniteLaw D) :
    ((FiniteLaw.product (fun _ : G => μ)).pair (FiniteLaw.product (fun _ : G => ν))).map mergeColoring =
      FiniteLaw.product (fun _ : G => μ.pair ν) := by
  classical
  apply FiniteLaw.ext_weight
  intro c
  let pair : (G → C) × (G → D) := (Prod.fst ∘ c, Prod.snd ∘ c)
  have hEvent (x : (G → C) × (G → D)) : mergeColoring x = c ↔ x = pair := by
    constructor
    · intro h
      apply Prod.ext
      · exact funext (fun a => congrArg Prod.fst (congrFun h a))
      · exact funext (fun a => congrArg Prod.snd (congrFun h a))
    · rintro rfl
      funext a
      exact Prod.eta (c a)
  rw [← FiniteLaw.probability_atom _ c, FiniteLaw.probability_map, FiniteLaw.probability]
  simp_rw [hEvent]
  rw [Finset.sum_ite_eq', ite_eq_left (mem_univ _)]
  change (∏ a : G, μ.weight (c a).1) * (∏ a : G, ν.weight (c a).2) =
    ∏ a : G, μ.weight (c a).1 * ν.weight (c a).2
  rw [prod_mul_distrib]

theorem first_product_splits {G : Type*} [Fintype G] [DecidableEq G]
    (p : ℝ) (hp : 0 ≤ p) (hp' : p ≤ 1 / 4) :
    ((FiniteLaw.product (fun _ : G => exteriorLaw p hp hp')).pair
      (FiniteLaw.product (fun _ : G => bernoulliLaw p hp hp'))).map mergeColoring =
    FiniteLaw.product (fun _ : G => firstLaw p hp hp') := by
  rw [pair_product_to_pointwise]
  have hEq : (exteriorLaw p hp hp').pair (bernoulliLaw p hp hp') = firstLaw p hp hp' := by
    apply FiniteLaw.ext_weight
    intro a
    rfl
  rw [hEq]

def exteriorBlock {G : Type*} {N : ℕ} (π : Fin N ≃ G) (x y : ℕ) (g : G) : Fin 3 :=
  if (π.symm g).val < x then 1 else if (π.symm g).val < x + y then 2 else 0

def bernoulliBlock {G : Type*} {N : ℕ} (π : Fin N ≃ G) (z : ℕ) (g : G) : Bool :=
  decide ((π.symm g).val < z)

private theorem mem_block_index {G : Type*} [Fintype G] [DecidableEq G] {N : ℕ}
    (π : Fin N ≃ G) (lo hi : ℕ) (g : G) :
    g ∈ block π lo hi ↔ lo ≤ (π.symm g).val ∧ (π.symm g).val < hi := by
  simp only [block, permutationPrefix, Finset.mem_sdiff, Finset.mem_filter, Finset.mem_univ, true_and]
  omega

private theorem exterior1_mem {G : Type*} [Fintype G] [DecidableEq G] {N : ℕ}
    (π : Fin N ≃ G) (x y : ℕ) (g : G) : g ∈ block π 0 x ↔ exteriorBlock π x y g = 1 := by
  rw [mem_block_index]
  unfold exteriorBlock
  split_ifs <;> simp_all

private theorem exterior2_mem {G : Type*} [Fintype G] [DecidableEq G] {N : ℕ}
    (π : Fin N ≃ G) (x y : ℕ) (g : G) : g ∈ block π x (x+y) ↔ exteriorBlock π x y g = 2 := by
  rw [mem_block_index]
  unfold exteriorBlock
  split_ifs <;> simp_all

private theorem exterior0_mem {G : Type*} [Fintype G] [DecidableEq G] {N : ℕ}
    (π : Fin N ≃ G) (x y : ℕ) (g : G) : g ∈ block π (x+y) N ↔ exteriorBlock π x y g = 0 := by
  have hg := (π.symm g).isLt
  rw [mem_block_index]
  unfold exteriorBlock
  split_ifs <;> simp_all <;> omega

private theorem exteriorBlock_hist {G : Type*} [Fintype G] [DecidableEq G] {N : ℕ}
    (π : Fin N ≃ G) (x y : ℕ) (hSize : x+y ≤ N) (i : Fin 3) :
    histogram (exteriorBlock π x y) i = ![N-(x+y), x, y] i := by
  unfold histogram
  fin_cases i
  · change (univ.filter fun g => exteriorBlock π x y g = 0).card = N-(x+y)
    rw [show univ.filter (fun g => exteriorBlock π x y g = 0) = block π (x+y) N by
      ext g; simp [← exterior0_mem], block_card π hSize le_rfl]
  · change (univ.filter fun g => exteriorBlock π x y g = 1).card = x
    rw [show univ.filter (fun g => exteriorBlock π x y g = 1) = block π 0 x by
      ext g; simp [← exterior1_mem], block_card π (by omega) (by omega), Nat.sub_zero]
  · change (univ.filter fun g => exteriorBlock π x y g = 2).card = y
    rw [show univ.filter (fun g => exteriorBlock π x y g = 2) = block π x (x+y) by
      ext g; simp [← exterior2_mem], block_card π (by omega) hSize]
    omega

private theorem bernoulliBlock_mem {G : Type*} [Fintype G] [DecidableEq G] {N : ℕ}
    (π : Fin N ≃ G) (z : ℕ) (g : G) : g ∈ block π 0 z ↔ bernoulliBlock π z g = true := by
  rw [mem_block_index]
  simp [bernoulliBlock]

private theorem bernoulliBlock_hist {G : Type*} [Fintype G] [DecidableEq G] {N : ℕ}
    (π : Fin N ≃ G) (z : ℕ) (hSize : z ≤ N) (i : Bool) :
    histogram (bernoulliBlock π z) i = if i then z else N-z := by
  unfold histogram
  cases i
  · change (univ.filter fun g => bernoulliBlock π z g = false).card = N-z
    rw [show univ.filter (fun g => bernoulliBlock π z g = false) = block π z N by
      ext g
      rw [Finset.mem_filter, mem_block_index]
      simp [bernoulliBlock], block_card π hSize le_rfl]
  · change (univ.filter fun g => bernoulliBlock π z g = true).card = z
    rw [show univ.filter (fun g => bernoulliBlock π z g = true) = block π 0 z by
      ext g; simp [← bernoulliBlock_mem], block_card π (by omega) hSize, Nat.sub_zero]

private theorem sum_histogram {G C : Type*} [Fintype G] [Fintype C] [DecidableEq C] (c : G → C) :
    (∑ i, histogram c i) = Fintype.card G := by
  classical
  unfold histogram
  rw [Finset.sum_card_fiberwise_eq_card_filter]
  simp

private theorem exterior_order {G : Type*} [Fintype G] [DecidableEq G] {N : ℕ}
    (π : Fin N ≃ G) (c : G → Fin 3) : ∃ σ : Fin N ≃ G,
      c = exteriorBlock σ (histogram c 1) (histogram c 2) := by
  have h := sum_histogram c
  rw [Fin.sum_univ_three, ← Fintype.card_congr π, Fintype.card_fin] at h
  let x := histogram c 1
  let y := histogram c 2
  change histogram c 0 + x + y = N at h
  have hHist (i : Fin 3) : histogram (exteriorBlock π x y) i = histogram c i := by
    rw [exteriorBlock_hist π x y (by omega)]
    fin_cases i
    · change N - (x+y) = histogram c 0
      omega
    all_goals rfl
  obtain ⟨σ, hσ⟩ := permutation_of_histogram (exteriorBlock π x y) c hHist
  refine ⟨π.trans σ, ?_⟩
  funext g
  change c g = exteriorBlock π x y (σ.symm g)
  simpa only [Equiv.apply_symm_apply] using hσ (σ.symm g)

private theorem bernoulli_order {G : Type*} [Fintype G] [DecidableEq G] {N : ℕ}
    (π : Fin N ≃ G) (c : G → Bool) : ∃ σ : Fin N ≃ G,
      c = bernoulliBlock σ (histogram c true) := by
  have h := sum_histogram c
  rw [Fintype.sum_bool, ← Fintype.card_congr π, Fintype.card_fin] at h
  let z := histogram c true
  change z + histogram c false = N at h
  have hHist (i : Bool) : histogram (bernoulliBlock π z) i = histogram c i := by
    rw [bernoulliBlock_hist π z (by omega)]
    cases i
    · change N-z = histogram c false
      omega
    · rfl
  obtain ⟨σ, hσ⟩ := permutation_of_histogram (bernoulliBlock π z) c hHist
  refine ⟨π.trans σ, ?_⟩
  funext g
  change c g = bernoulliBlock π z (σ.symm g)
  simpa only [Equiv.apply_symm_apply] using hσ (σ.symm g)

def firstTriple {G : Type*} [Fintype G] [DecidableEq G] (c : G → Fin 3 × Bool) : Triple G :=
  fun i => sampledSet (firstContains i) c

private theorem firstTriple_blocks {G : Type*} [Fintype G] [DecidableEq G] {N : ℕ}
    (π σ : Fin N ≃ G) (x y z : ℕ) :
    firstTriple (mergeColoring (exteriorBlock π x y, bernoulliBlock σ z)) = firstBlocks π σ x y z := by
  classical
  funext i
  ext g
  fin_cases i
  · change g ∈ sampledSet (firstContains 0) _ ↔ g ∈ block π 0 x
    rw [exterior1_mem π x y g, sampledSet, Finset.mem_filter]
    simp [firstContains, mergeColoring]
  · change g ∈ sampledSet (firstContains 1) _ ↔ g ∈ block π x (x+y)
    rw [exterior2_mem, sampledSet, Finset.mem_filter]
    simp [firstContains, mergeColoring]
  · change g ∈ sampledSet (firstContains 2) _ ↔ g ∈ block σ 0 z
    rw [bernoulliBlock_mem, sampledSet, Finset.mem_filter]
    simp [firstContains, mergeColoring]

private theorem independent_marginals {A B C D : Type*} [Fintype A] [Fintype B]
    [Fintype C] [Fintype D] (μ : FiniteLaw A) (ν : FiniteLaw B)
    (μ' : FiniteLaw C) (ν' : FiniteLaw D) (f : A → C) (g : B → D)
    (hf : ∀ P : C → Prop, μ.probability (fun a => P (f a)) = μ'.probability P)
    (hg : ∀ P : D → Prop, ν.probability (fun b => P (g b)) = ν'.probability P)
    (P : C × D → Prop) :
    (μ.pair ν).probability (fun x => P (f x.1, g x.2)) = (μ'.pair ν').probability P := by
  calc
    _ = (μ'.pair ν).probability (fun x => P (x.1, g x.2)) := by
      rw [FiniteLaw.pair_swap_probability μ ν, FiniteLaw.pair_swap_probability μ' ν]
      rw [FiniteLaw.pair_probability, FiniteLaw.pair_probability]
      apply Finset.sum_congr rfl
      intro b _
      change ν.weight b * μ.probability (fun a => P (f a, g b)) =
        ν.weight b * μ'.probability (fun c => P (c, g b))
      rw [hf (fun c => P (c, g b))]
    _ = _ := by
      rw [FiniteLaw.pair_probability, FiniteLaw.pair_probability]
      apply Finset.sum_congr rfl
      intro c _
      rw [hg (fun d => P (c, d))]

abbrev FirstLawJoint (G : Type*) := ((G → Fin 3) × (G → Fin 3)) × ((G → Bool) × (G → Bool))

def FirstResizeCoupling {G : Type*} [Fintype G] [DecidableEq G] {N : ℕ}
    (π : Fin N ≃ G) (p : ℝ) (hp : 0 ≤ p) (hp' : p ≤ 1 / 4) (m : ℕ) : Prop :=
  ∃ joint : FiniteLaw (FirstLawJoint G),
    (∀ P : (G → Fin 3 × Bool) → Prop, joint.probability (fun y => P (mergeColoring (y.1.1, y.2.1))) =
      (FiniteLaw.product (fun _ : G => firstLaw p hp hp')).probability P) ∧
    (∀ P : Triple G → Prop, joint.probability (fun y => P (firstTriple (mergeColoring (y.1.2, y.2.2)))) =
      ((FiniteLaw.uniform (Equiv.Perm G)).pair (FiniteLaw.uniform (Equiv.Perm G))).probability
        (fun σ => P (firstBlocks (π.trans σ.1.symm) (π.trans σ.2.symm) m m m))) ∧
    (∀ y, 0 < joint.weight y → ∀ e : ℕ,
      max (histogram y.1.1 1) m - min (histogram y.1.1 1) m ≤ e →
      max (histogram y.1.1 2) m - min (histogram y.1.1 2) m ≤ e →
      max (histogram y.2.1 true) m - min (histogram y.2.1 true) m ≤ e →
      differenceSize (firstTriple (mergeColoring (y.1.1, y.2.1)))
        (firstTriple (mergeColoring (y.1.2, y.2.2))) ≤ 5 * e)

theorem first_fixed_size_coupling {G : Type*} [Fintype G] [DecidableEq G] {N : ℕ}
    (π : Fin N ≃ G) (p : ℝ) (hp : 0 ≤ p) (hp' : p ≤ 1 / 4) {m : ℕ} (hSize : 2 * m ≤ N) :
    FirstResizeCoupling π p hp hp' m := by
  classical
  choose orderX hOrderX using exterior_order π
  choose orderZ hOrderZ using bernoulli_order π
  let xResize (c : G → Fin 3) := exteriorBlock (orderX c) m m
  let zResize (c : G → Bool) := bernoulliBlock (orderZ c) m
  obtain ⟨X, hXprod, hXfix, hXsupp⟩ := resize_coloring_coupling (exteriorLaw p hp hp')
    (exteriorBlock π m m) xResize (by
      intro c i
      dsimp only [xResize]
      rw [exteriorBlock_hist _ m m (by omega), exteriorBlock_hist _ m m (by omega)])
  obtain ⟨Z, hZprod, hZfix, hZsupp⟩ := resize_coloring_coupling (bernoulliLaw p hp hp')
    (bernoulliBlock π m) zResize (by
      intro c i
      dsimp only [zResize]
      rw [bernoulliBlock_hist _ m (by omega), bernoulliBlock_hist _ m (by omega)])
  refine ⟨X.pair Z, ?_, ?_, ?_⟩
  · intro P
    rw [independent_marginals X Z _ _ Prod.fst Prod.fst hXprod hZprod (fun y => P (mergeColoring y))]
    rw [← FiniteLaw.probability_map, first_product_splits]
  · intro P
    let U := FiniteLaw.uniform (Equiv.Perm G)
    let f (ρ : Equiv.Perm G) := exteriorBlock π m m ∘ ρ
    let g (ρ : Equiv.Perm G) := bernoulliBlock π m ∘ ρ
    have hX' (A : (G → Fin 3) → Prop) :
        X.probability (fun y => A y.2) = (U.map f).probability A := by
      rw [FiniteLaw.probability_map]
      exact hXfix A
    have hZ' (A : (G → Bool) → Prop) :
        Z.probability (fun y => A y.2) = (U.map g).probability A := by
      rw [FiniteLaw.probability_map]
      exact hZfix A
    rw [independent_marginals X Z _ _ Prod.snd Prod.snd hX' hZ' (fun y => P (firstTriple (mergeColoring y)))]
    rw [← independent_marginals U U _ _ f g (fun _ => (FiniteLaw.probability_map _ _ _).symm)
      (fun _ => (FiniteLaw.probability_map _ _ _).symm)]
    have hf (ρ : Equiv.Perm G) : f ρ = exteriorBlock (π.trans ρ.symm) m m := rfl
    have hg (ρ : Equiv.Perm G) : g ρ = bernoulliBlock (π.trans ρ.symm) m := rfl
    simp only [hf, hg, firstTriple_blocks]
    rfl
  · intro y hy e hx hy' hz
    have hXpos : 0 < X.weight y.1 := by
      by_contra hn
      exact (not_lt.mpr (mul_nonpos_of_nonpos_of_nonneg (le_of_not_gt hn) (Z.nonnegative _))) hy
    have hZpos : 0 < Z.weight y.2 := by
      by_contra hn
      exact (not_lt.mpr (mul_nonpos_of_nonneg_of_nonpos (X.nonnegative _) (le_of_not_gt hn))) hy
    obtain ⟨cx, σ, hX₁, hX₂⟩ := hXsupp y.1 hXpos
    obtain ⟨cz, τ, hZ₁, hZ₂⟩ := hZsupp y.2 hZpos
    rw [hX₁, histogram_permute] at hx hy'
    rw [hZ₁, histogram_permute] at hz
    have hXleft : y.1.1 = exteriorBlock ((orderX cx).trans σ.symm) (histogram cx 1) (histogram cx 2) :=
      hX₁.trans (congrArg (fun f : G → Fin 3 => f ∘ σ) (hOrderX cx))
    have hZleft : y.2.1 = bernoulliBlock ((orderZ cz).trans τ.symm) (histogram cz true) :=
      hZ₁.trans (congrArg (fun f : G → Bool => f ∘ τ) (hOrderZ cz))
    have hXright : y.1.2 = exteriorBlock ((orderX cx).trans σ.symm) m m := hX₂
    have hZright : y.2.2 = bernoulliBlock ((orderZ cz).trans τ.symm) m := hZ₂
    rw [hXleft, hZleft, hXright, hZright, firstTriple_blocks, firstTriple_blocks]
    exact first_blocks_resize _ _ hx hy' hz

def FirstCountError {G : Type*} [Fintype G] [DecidableEq G]
    (c : G → Fin 3 × Bool) (m e : ℕ) : Prop :=
  let err (i : Fin 3) := e < max (firstTriple c i).card m - min (firstTriple c i).card m
  (err 0 ∨ err 1) ∨ err 2

private theorem first_card_zero {G : Type*} [Fintype G] [DecidableEq G]
    (x : G → Fin 3) (z : G → Bool) : (firstTriple (mergeColoring (x,z)) 0).card = histogram x 1 := by
  classical
  unfold firstTriple sampledSet histogram
  congr 1
  ext a
  rw [Finset.mem_filter, Finset.mem_filter]
  simp [firstContains, mergeColoring]

private theorem first_card_one {G : Type*} [Fintype G] [DecidableEq G]
    (x : G → Fin 3) (z : G → Bool) : (firstTriple (mergeColoring (x,z)) 1).card = histogram x 2 := by
  classical
  unfold firstTriple sampledSet histogram
  congr 1
  ext a
  rw [Finset.mem_filter, Finset.mem_filter]
  simp [firstContains, mergeColoring]

private theorem first_card_two {G : Type*} [Fintype G] [DecidableEq G]
    (x : G → Fin 3) (z : G → Bool) : (firstTriple (mergeColoring (x,z)) 2).card = histogram z true := by
  classical
  unfold firstTriple sampledSet histogram
  congr 1
  ext a
  rw [Finset.mem_filter, Finset.mem_filter]
  simp [firstContains, mergeColoring]

theorem first_fixed_failure_bound {G : Type*} [Fintype G] [DecidableEq G] [AddCommGroup G]
    {N : ℕ} (π : Fin N ≃ G) (p : ℝ) (hp : 0 ≤ p) (hp' : p ≤ 1 / 4) {m e : ℕ} (hSize : 2 * m ≤ N)
    {r r' : ℝ} (hSlack : (5 * e : ℝ) + r' ≤ r) :
    ((FiniteLaw.uniform (Equiv.Perm G)).pair (FiniteLaw.uniform (Equiv.Perm G))).probability
        (fun σ => ¬ RobustSumMatching (firstBlocks (π.trans σ.1.symm) (π.trans σ.2.symm) m m m) r') ≤
      (FiniteLaw.product (fun _ : G => firstLaw p hp hp')).probability (fun c => ¬ Robust (flipThird (firstTriple c)) r) +
      (FiniteLaw.product (fun _ : G => firstLaw p hp hp')).probability (fun c => FirstCountError c m e) := by
  classical
  obtain ⟨joint, hProduct, hFixed, hCost⟩ := first_fixed_size_coupling π p hp hp' hSize
  simp_rw [← robust_sum_matching_flip]
  rw [← hFixed (fun R => ¬ Robust (flipThird R) r')]
  rw [← hProduct (fun c => ¬ Robust (flipThird (firstTriple c)) r)]
  rw [← hProduct (fun c => FirstCountError c m e)]
  refine (coupled_robustness_failure joint
    (fun y => flipThird (firstTriple (mergeColoring (y.1.1, y.2.1))))
    (fun y => flipThird (firstTriple (mergeColoring (y.1.2, y.2.2)))) r r').trans ?_
  apply add_le_add_right
  apply FiniteLaw.probability_mono_support joint
  intro y hPos hTooFar
  by_contra hBlock
  simp only [FirstCountError, not_or, not_lt, first_card_zero, first_card_one, first_card_two] at hBlock
  have hBound : (differenceSize (firstTriple (mergeColoring (y.1.1, y.2.1)))
      (firstTriple (mergeColoring (y.1.2, y.2.2))) : ℝ) ≤ 5 * e := by
    exact_mod_cast hCost y hPos e hBlock.1.1 hBlock.1.2 hBlock.2
  have hContra := (add_le_add_left hBound r').trans hSlack
  exact (not_lt.mpr hContra) (by simpa only [differenceSize_flipThird] using hTooFar)

theorem first_count_tail {G : Type*} [Fintype G] [DecidableEq G] [Nonempty G]
    (p : ℝ) (hp : 0 ≤ p) (hp' : p ≤ 1 / 4) (m e : ℕ)
    (hMean : (Fintype.card G : ℝ) * p = m)
    (hError : Real.sqrt (Fintype.card G : ℝ) * Real.log (Fintype.card G : ℝ) < (e : ℝ) + 1) :
    (FiniteLaw.product (fun _ : G => firstLaw p hp hp')).probability
        (fun c => FirstCountError c m e) ≤
      8 * Real.exp (-(Real.log (Fintype.card G : ℝ)) ^ 2 / 4) := by
  let μ := firstLaw p hp hp'
  let law := FiniteLaw.product (fun _ : G => μ)
  let E (i : Fin 3) (c : G → Fin 3 × Bool) := e < max (firstTriple c i).card m - min (firstTriple c i).card m
  have hEach (i : Fin 3) : law.probability (E i) ≤ 2 * Real.exp (-(Real.log (Fintype.card G : ℝ)) ^ 2 / 4) := by
    apply le_trans _ (sampledSet_logarithmic_tail (G := G) μ (firstContains i) hp (by linarith)
      (first_marginal p hp hp' i))
    apply FiniteLaw.probability_mono
    intro c hc
    rw [hMean, ← nat_distance_cast]
    have hNat : e + 1 ≤ max (firstTriple c i).card m - min (firstTriple c i).card m := hc
    exact hError.le.trans (by exact_mod_cast hNat)
  have hUnion := (law.probability_or_le (fun c => E 0 c ∨ E 1 c) (E 2)).trans
    (add_le_add_left (law.probability_or_le (E 0) (E 1)) _)
  refine hUnion.trans ((add_le_add (add_le_add (hEach 0) (hEach 1)) (hEach 2)).trans ?_)
  linarith [Real.exp_nonneg (-(Real.log (Fintype.card G : ℝ)) ^ 2 / 4)]

open Filter in
theorem first_fixed_size_of_cyclic43 (hHP : CyclicRandomHallPaige43)
    (p r : ℕ → ℝ) (m e : ℕ → ℕ) (hPos : ∀ n, 0 < p n) (hSmall : ∀ n, p n ≤ 1 / 4)
    (hThreshold : ∀ᶠ n : ℕ in atTop, ((n + 1 : ℕ) : ℝ) ^ (-(1 / 10 ^ 101 : ℝ)) ≤ (p n)^2 / 4)
    (hSize : ∀ᶠ n : ℕ in atTop, 2 * m n ≤ n + 1)
    (hMean : ∀ᶠ n : ℕ in atTop, ((n + 1 : ℕ) : ℝ) * p n = m n)
    (hError : ∀ᶠ n : ℕ in atTop,
      Real.sqrt ((n + 1 : ℕ) : ℝ) * Real.log ((n + 1 : ℕ) : ℝ) < (e n : ℝ) + 1)
    (hSlack : ∀ᶠ n : ℕ in atTop, (5 * e n : ℝ) + r n ≤ hpRadius (n + 1) ((p n)^2 / 4)) :
    Tendsto (fun n => ((FiniteLaw.uniform (Equiv.Perm (ZMod (n+1)))).pair
      (FiniteLaw.uniform (Equiv.Perm (ZMod (n+1))))).probability
      (fun σ => RobustSumMatching (firstBlocks (((ZMod.finEquiv (n+1)).toEquiv).trans σ.1.symm)
        (((ZMod.finEquiv (n+1)).toEquiv).trans σ.2.symm) (m n) (m n) (m n)) (r n))) atTop (𝓝 1) := by
  let law (n : ℕ) := FiniteLaw.product (fun _ : ZMod (n + 1) => firstLaw (p n) (hPos n).le (hSmall n))
  let fixLaw (n : ℕ) := (FiniteLaw.uniform (Equiv.Perm (ZMod (n+1)))).pair
    (FiniteLaw.uniform (Equiv.Perm (ZMod (n+1))))
  let fixed (n : ℕ) := (fixLaw n).probability (fun σ => ¬ RobustSumMatching
    (firstBlocks (((ZMod.finEquiv (n+1)).toEquiv).trans σ.1.symm)
      (((ZMod.finEquiv (n+1)).toEquiv).trans σ.2.symm) (m n) (m n) (m n)) (r n))
  let failed (n : ℕ) := (law n).probability
    (fun c => ¬ Robust (flipThird (firstTriple c)) (hpRadius (n + 1) ((p n)^2 / 4)))
  have hSuccess := first_product_robust_of_cyclic43 hHP p hPos hSmall hThreshold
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
    have hCard : Fintype.card (ZMod (n+1)) = n+1 := ZMod.card _
    have hBound := first_fixed_failure_bound (((ZMod.finEquiv (n+1)).toEquiv)) (p n) (hPos n).le (hSmall n) hN hR
    have hTail := first_count_tail (G := ZMod (n+1)) (p n) (hPos n).le (hSmall n) (m n) (e n)
      (by rwa [hCard]) (by rwa [hCard])
    simpa only [fixed, fixLaw, failed, law, hCard, Nat.cast_add, Nat.cast_one] using
      hBound.trans (add_le_add_right hTail _)
  have hFixed : Tendsto fixed atTop (𝓝 0) :=
    tendsto_of_tendsto_of_tendsto_of_le_of_le' tendsto_const_nhds (by simpa only [add_zero] using hSum)
      (Eventually.of_forall (fun _ => FiniteLaw.probability_nonnegative _ _)) hUpper
  simpa only [fixed, fixLaw, FiniteLaw.probability_not, sub_sub_cancel, sub_zero] using hOne.sub hFixed

end

end HarmoniousTrees.DenseExact
