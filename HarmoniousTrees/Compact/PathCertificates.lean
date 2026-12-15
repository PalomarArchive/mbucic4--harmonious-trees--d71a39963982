module

public import HarmoniousTrees.Compact.PathStatistics
public import HarmoniousTrees.Compact.PathParameters
public import HarmoniousTrees.HallPaigeFanProbability

@[expose] public section

/-! Simultaneous existence of a path-model sample with the required exact statistics. -/

open Finset
open scoped BigOperators ZMod

namespace HarmoniousTrees.CompactDense

open DenseExact WeightedGreedy

noncomputable section

variable {n : ℕ} [NeZero n]

def PathStatisticsGood (steps used colorSteps : Finset (ZMod n)) (p d : ℝ)
    (draw : ZMod n → PathCoin) : Prop :=
    let raw := pathZeroSumModel steps used colorSteps draw
    (∀ i, |((raw i).card : ℝ)-n*p| < d) ∧
    (∀ i k, k ≠ 0 → ‖𝓕 (fun x => (indicator (raw i) x : ℂ)) k‖ < 2*d) ∧
    (∀ i j : Fin 3, i ≠ j → ∀ a : ZMod n,
      |((pairsFor raw i j a).card : ℝ)-n*p^2| < d+2*(73 : ℝ)^2)

theorem exists_path_raw_statistics_and (steps used colorSteps : Finset (ZMod n)) (hUsed : used ⊆ steps)
    (hSteps : steps.card = 4) (hActual : used.card = 3) (hColors : colorSteps.card = 2)
    {p t d : ℝ} (hp : 0 ≤ p) (hp' : p ≤ 1/64) (ht : 0 ≤ t)
    (htK : t*146 ≤ 1) (extra : (ZMod n → PathCoin) → Prop)
    (hFail : ∀ (qx qy qz : ℝ) (hx : 0 ≤ qx) (hy : 0 ≤ qy) (hz : 0 ≤ qz)
        (hx' : qx ≤ 1/4) (hy' : qy ≤ 1/4) (hz' : qz ≤ 1/4),
      p/3 ≤ qx → p ≤ qy → p ≤ qz →
      (∀ x i, (FiniteLaw.product (fun _ : ZMod n => pathCoinLaw qx qy qz hx hy hz hx' hy' hz')).probability
        (fun draw => x ∈ pathModel steps used colorSteps draw i) = p) →
      (3+12*(n : ℝ))*(4*Real.exp (-(t*d)+(n : ℝ)*(t*146)^2)) +
        (FiniteLaw.product (fun _ : ZMod n => pathCoinLaw qx qy qz hx hy hz hx' hy' hz')).probability
          (fun x => ¬extra x) < 1) :
    ∃ draw : ZMod n → PathCoin, PathStatisticsGood steps used colorSteps p d draw ∧ extra draw := by
  classical
  obtain ⟨qx,qy,qz,hx,hy,hz,hx',hy',hz',hQx,hQy,hQz,hDensity⟩ :=
    exists_equal_density_path_model steps used colorSteps hUsed hSteps hActual hColors hp hp'
  let μ := pathCoinLaw qx qy qz hx hy hz hx' hy' hz'
  let law := FiniteLaw.product (fun _ : ZMod n => μ)
  let raw := pathZeroSumModel steps used colorSteps
  have hChance (i : Fin 3) (x : ZMod n) : law.probability (fun draw => x ∈ raw draw i) = p := by
    change (FiniteLaw.product (fun _ : ZMod n => μ)).probability
      (fun draw => x ∈ pathZeroSumModel steps used colorSteps draw i) = p
    simp_rw [mem_path_zero_sum]
    exact hDensity (pathSite i x) i
  let C := (pathFootprintOffsets steps colorSteps).card
  have hBlock : (blockingOffsets steps).card ≤ 16 := by simpa [hSteps] using card_blockingOffsets_le steps
  have hColor : (blockingOffsets colorSteps).card ≤ 4 := by simpa [hColors] using card_blockingOffsets_le colorSteps
  have hCount : C ≤ 73 := by
    apply (card_insert_le _ _).trans
    apply Nat.add_le_add_right
    apply (card_union_le _ _).trans
    have hImage (d : ZMod n) :
        ((insert 0 (blockingOffsets steps)).image (fun u => u-d)).card ≤ 17 :=
      card_image_le.trans ((card_insert_le _ _).trans (by omega))
    have hUnion : (steps.biUnion (fun d => (insert 0 (blockingOffsets steps)).image (fun u => u-d))).card ≤ 68 := by
      apply card_biUnion_le.trans
      exact (sum_le_sum (fun x _ => hImage x)).trans_eq (by simp [hSteps])
    omega
  have hC₁ : (C : ℝ) ≤ 73 := by exact_mod_cast hCount
  have htC : t*(2*(C : ℝ)) ≤ 1 :=
    (mul_le_mul_of_nonneg_left (by linarith) ht).trans htK
  have hCDouble : (C : ℝ) ≤ 2*C := by linarith [show (0 : ℝ) ≤ (C : ℝ) by positivity]
  have htC' : t*C ≤ 1 := (mul_le_mul_of_nonneg_left hCDouble ht).trans htC
  let T (K : ℝ) := Real.exp (-(t*d)+(n : ℝ)*(t*K)^2)
  have hT (K : ℝ) (h0 : 0 ≤ K) (hK : K ≤ 146) : T K ≤ T 146 := by
    apply Real.exp_le_exp.mpr
    exact add_le_add le_rfl (mul_le_mul_of_nonneg_left
      (pow_le_pow_left₀ (mul_nonneg ht h0) (mul_le_mul_of_nonneg_left hK ht) 2) (by positivity))
  let Bad := Fin 3 ⊕ ((Fin 3 × ZMod n) ⊕ (Fin 3 × Fin 3 × ZMod n))
  let event (u : Bad) (x : ZMod n → PathCoin) : Prop :=
    match u with
    | .inl i => d ≤ |((raw x i).card : ℝ)-n*p|
    | .inr (.inl (i,k)) => k ≠ 0 ∧ 2*d ≤ ‖𝓕 (fun z => (indicator (raw x i) z : ℂ)) k‖
    | .inr (.inr (i,j,a)) => i ≠ j ∧ d+2*(73 : ℝ)^2 ≤ |((pairsFor (raw x) i j a).card : ℝ)-n*p^2|
  have hLocal (i : Fin 3) := path_part_card_and_fourier_tails steps used colorSteps hUsed hx hy hz hx' hy' hz'
    i p (hChance i) ht d htC'
  have hBound (u : Bad) : law.probability (event u) ≤ 4*T 146 := by
    rcases u with i | ⟨i,k⟩ | ⟨i,j,a⟩
    · exact (hLocal i).1.trans (show 2*T C ≤ 4*T 146 by
        linarith [hT C (by positivity) (by linarith),show 0 ≤ T C by exact Real.exp_nonneg _])
    · by_cases hk : k = 0
      · simp [event,hk,FiniteLaw.probability,T,Real.exp_nonneg]
      · exact (FiniteLaw.probability_mono law (fun x h => h.2)).trans ((hLocal i).2 k hk |>.trans
          (mul_le_mul_of_nonneg_left (hT C (by positivity) (by linarith)) (by norm_num)))
    · by_cases hij : i = j
      · simp [event,hij,FiniteLaw.probability,T,Real.exp_nonneg]
      · have hTail := path_pair_tail steps used colorSteps hUsed hx hy hz hx' hy' hz' i j hij a
          hp (by linarith) hChance ht d htC
        have hCard : d+2*(C : ℝ)^2 ≤ d+2*(73 : ℝ)^2 :=
          add_le_add le_rfl (mul_le_mul_of_nonneg_left (pow_le_pow_left₀ (by positivity) hC₁ 2) (by norm_num))
        apply (FiniteLaw.probability_mono law (fun x h => hCard.trans h.2)).trans (hTail.trans ?_)
        change 2*T (2*C) ≤ 4*T 146
        linarith [hT (2*C) (by positivity) (by linarith),show 0 ≤ T (2*C) by exact Real.exp_nonneg _]
  have hProb : law.probability (fun x => ∃ u, event u x) ≤
      (3+12*(n : ℝ))*(4*Real.exp (-(t*d)+(n : ℝ)*(t*146)^2)) := by
    refine (law.probability_exists_le_sum event).trans ?_
    apply (sum_le_sum (fun u (_ : u ∈ univ) => hBound u)).trans_eq
    have hN : (Fintype.card Bad : ℝ) = 3+12*(n : ℝ) := by
      simp only [Bad,Fintype.card_sum,Fintype.card_prod,Fintype.card_fin,ZMod.card,Nat.cast_add,Nat.cast_mul,Nat.cast_ofNat]
      ring
    simp only [sum_const,nsmul_eq_mul,card_univ,hN,T]
  obtain ⟨draw,hNoBad,hExtra⟩ := law.exists_outside_two_events (fun x => ∃ u, event u x)
    (fun x => ¬extra x)
    ((add_le_add hProb le_rfl).trans_lt (hFail qx qy qz hx hy hz hx' hy' hz' hQx hQy hQz hDensity))
  have hDraw (i : Bad) : ¬event i draw := fun h => hNoBad ⟨i,h⟩
  refine ⟨draw,?_,not_not.mp hExtra⟩
  exact ⟨fun i => not_le.mp (hDraw (.inl i)),
    fun i k hk => not_le.mp (fun h => hDraw (.inr (.inl (i,k))) ⟨hk,h⟩),
    fun i j hij a => not_le.mp (fun h => hDraw (.inr (.inr (i,j,a))) ⟨hij,h⟩)⟩

theorem exists_path_raw_statistics (steps used colorSteps : Finset (ZMod n)) (hUsed : used ⊆ steps)
    (hSteps : steps.card = 4) (hActual : used.card = 3) (hColors : colorSteps.card = 2)
    {p t d : ℝ} (hp : 0 ≤ p) (hp' : p ≤ 1/64) (ht : 0 ≤ t)
    (htK : t*146 ≤ 1) (hFail : (3+12*(n : ℝ))*(4*Real.exp (-(t*d)+(n : ℝ)*(t*146)^2)) < 1) :
    ∃ draw : ZMod n → PathCoin, PathStatisticsGood steps used colorSteps p d draw := by
  obtain ⟨draw,h⟩ := exists_path_raw_statistics_and steps used colorSteps hUsed hSteps hActual hColors
    hp hp' ht htK (fun _ => True) (fun _ _ _ _ _ _ _ _ _ _ _ _ _ => by
      simpa [FiniteLaw.probability] using hFail)
  exact ⟨draw,h.1⟩

end

end HarmoniousTrees.CompactDense
