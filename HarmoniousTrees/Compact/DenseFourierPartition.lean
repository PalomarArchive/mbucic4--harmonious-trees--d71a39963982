module

public import HarmoniousTrees.Compact.DenseQuotaPartition
public import HarmoniousTrees.Compact.DenseProductStatistics

@[expose] public section

/-! Partition a Fourier-uniform set into blocks of prescribed sizes. -/

open Finset
open scoped BigOperators Classical ZMod symmDiff

namespace HarmoniousTrees.CompactDense

open DenseExact WeightedGreedy CyclicConvolution

noncomputable section

variable {n : ℕ} [NeZero n]

def setFourier (S : Finset (ZMod n)) (k : ZMod n) : ℂ :=
  𝓕 (fun x => (indicator S x : ℂ)) k

theorem set_fourier_dist_le_symmDiff (A B : Finset (ZMod n)) (k : ZMod n) :
    ‖setFourier A k-setFourier B k‖ ≤ ((A ∆ B).card : ℝ) := by
  let char (x : ZMod n) : ℂ := ZMod.stdAddChar (-(x*k))
  have h : setFourier A k-setFourier B k =
      ∑ x, char x*((indicator A x : ℂ)-(indicator B x : ℂ)) := by
    rw [setFourier,setFourier,ZMod.dft_apply,ZMod.dft_apply,← sum_sub_distrib]
    apply sum_congr rfl
    intro x _
    exact (mul_sub _ _ _).symm
  rw [h]
  refine (norm_sum_le _ _).trans ?_
  have hTerm (x : ZMod n) : ‖char x*((indicator A x : ℂ)-(indicator B x : ℂ))‖ = indicator (A ∆ B) x := by
    rw [norm_mul,show ‖char x‖=1 by simp [char,ZMod.stdAddChar_apply],one_mul]
    by_cases ha : x ∈ A <;> by_cases hb : x ∈ B <;> norm_num [indicator,mem_symmDiff,ha,hb]
  simp_rw [hTerm,indicator,← sum_filter]
  simp

variable {J : Type*} [Fintype J] [DecidableEq J]

private def quotaLaw (base : Finset (ZMod n)) (quota : J → ℕ) (hQuota : ∑ j, quota j ≤ base.card)
    (hBase : base.Nonempty) : FiniteLaw (Option J) := by
  let p (j : J) : ℝ := (quota j : ℝ)/base.card
  have hPos : 0 < (base.card : ℝ) := by exact_mod_cast card_pos.mpr hBase
  have hSum : ∑ j, p j ≤ 1 := by
    simp only [p,← sum_div]
    exact (div_le_one hPos).mpr (by exact_mod_cast hQuota)
  refine ⟨fun j => j.elim (1-∑ j, p j) p,?_,?_⟩
  · rintro (_ | j)
    · exact sub_nonneg.mpr hSum
    · exact div_nonneg (by positivity) hPos.le
  · rw [Fintype.sum_option]
    change (1-∑ j, p j)+(∑ j, p j)=1
    ring

private theorem cast_quota_error (a b : ℕ) :
    ((a-b+(b-a) : ℕ) : ℝ)=|(a : ℝ)-b| := by
  rcases le_total a b with h | h
  · rw [Nat.sub_eq_zero_of_le h,zero_add,Nat.cast_sub h,abs_of_nonpos (by exact sub_nonpos.mpr (by exact_mod_cast h))]
    ring
  · rw [Nat.sub_eq_zero_of_le h,add_zero,Nat.cast_sub h,abs_of_nonneg (by exact sub_nonneg.mpr (by exact_mod_cast h))]

theorem exists_fourier_quota_blocks (base : Finset (ZMod n)) (hBase : base.Nonempty)
    (quota : J → ℕ) (hQuota : ∑ j, quota j ≤ base.card)
    {t d : ℝ} (ht : 0 ≤ t) (ht' : t ≤ 1)
    (hFailure : (Fintype.card J : ℝ)*(1+n)*(4*Real.exp (-(t*d)+(n : ℝ)*t^2)) < 1) :
    ∃ part : J → Finset (ZMod n), (∀ j, part j ⊆ base ∧ (part j).card=quota j) ∧
      (∀ i j, i ≠ j → Disjoint (part i) (part j)) ∧
      ∀ j k, ‖setFourier (part j) k‖ ≤ (quota j : ℝ)/base.card*‖setFourier base k‖+3*d := by
  let p (j : J) : ℝ := (quota j : ℝ)/base.card
  let μ := quotaLaw base quota hQuota hBase
  let laws (_ : ZMod n) := μ
  let law := FiniteLaw.product laws
  let block (j : J) (draw : ZMod n → Option J) := base.filter (fun x => draw x=some j)
  let tail := Real.exp (-(t*d)+(n : ℝ)*t^2)
  have hPos : 0 < (base.card : ℝ) := by exact_mod_cast card_pos.mpr hBase
  have hP (j : J) : 0 ≤ p j := div_nonneg (by positivity) hPos.le
  have hDensity (j : J) (x : ZMod n) : productSiteDensity laws (block j) x = p j*indicator base x := by
    unfold productSiteDensity
    by_cases hx : x ∈ base
    · have hEq : (fun draw => x ∈ block j draw) = (fun draw => draw x=some j) :=
        funext fun _ => propext (by simp [block,hx])
      rw [hEq,product_coordinate_atom]
      simp only [laws,μ,quotaLaw,Option.elim_some,indicator,hx,ite_true,mul_one,p]
    · have hEq : (fun draw => x ∈ block j draw) = (fun _ => False) :=
        funext fun _ => propext (by simp [block,hx])
      rw [hEq]
      simp [FiniteLaw.probability,indicator,hx]
  have hD₀ (j : J) : (∑ x, productSiteDensity laws (block j) x) = quota j := by
    simp_rw [hDensity,← mul_sum,indicator,← sum_filter,filter_mem_eq_inter,univ_inter]
    simp only [sum_const,nsmul_eq_mul,mul_one]
    dsimp only [p]
    field_simp
  have hDFT (j : J) (k : ZMod n) :
      𝓕 (fun x => (productSiteDensity laws (block j) x : ℂ)) k = (p j : ℂ)*setFourier base k := by
    rw [setFourier,ZMod.dft_apply,ZMod.dft_apply,mul_sum]
    apply sum_congr rfl
    intro x _
    rw [hDensity,Complex.ofReal_mul]
    ring
  let sites (x : ZMod n) : Finset (ZMod n) := {x}
  have hLoc (j : J) (x : ZMod n) (a b : ZMod n → Option J) (h : ∀ s ∈ sites x, a s=b s) :
      x ∈ block j a ↔ x ∈ block j b := by
    simp only [block,mem_filter,h x (mem_singleton_self _)]
  have hUses (s : ZMod n) : ((univ : Finset (ZMod n)).filter (fun x => s ∈ sites x)).card ≤ 1 := by
    have hSet : ((univ : Finset (ZMod n)).filter (fun x => s ∈ sites x))={s} := by ext x; simp [sites,eq_comm]
    rw [hSet,card_singleton]
  let Bad := J × (Option (ZMod n))
  let event (u : Bad) (draw : ZMod n → Option J) : Prop := u.2.elim
    (d ≤ |((block u.1 draw).card : ℝ)-quota u.1|)
    (fun k => 2*d ≤ ‖setFourier (block u.1 draw) k-(p u.1 : ℂ)*setFourier base k‖)
  have ht₁ : t*(1 : ℕ) ≤ 1 := by simpa using ht'
  have hBound (u : Bad) : law.probability (event u) ≤ 4*tail := by
    rcases u with ⟨j,_|k⟩
    · have h := local_product_card_tail laws (block j) sites 1 (by decide) (hLoc j) hUses ht ht₁ d
      simp only [hD₀,Nat.cast_one,mul_one] at h
      exact h.trans (by dsimp only [tail]; linarith [Real.exp_nonneg (-(t*d)+(n : ℝ)*t^2)])
    · have h := local_product_fourier_tail laws (block j) sites 1 (by decide) (hLoc j) hUses k ht ht₁ d
      simpa only [hDFT,Nat.cast_one,mul_one,event,Option.elim_some,setFourier,tail] using h
  have hNo : law.probability (fun draw => ∃ u, event u draw) < 1 := by
    refine (law.probability_exists_le_sum event).trans_lt ((sum_le_sum (fun u _ => hBound u)).trans_lt ?_)
    simpa only [sum_const,nsmul_eq_mul,card_univ,Bad,Fintype.card_prod,Fintype.card_option,ZMod.card,
      Nat.cast_mul,Nat.cast_add,Nat.cast_one,add_comm (n : ℝ) 1,tail,mul_assoc] using hFailure
  obtain ⟨draw,hDraw,_⟩ := law.exists_outside_two_events (fun draw => ∃ u, event u draw) (fun _ => False)
    (by simpa only [FiniteLaw.probability,ite_false,sum_const_zero,add_zero] using hNo)
  have hSize (j : J) : |((block j draw).card : ℝ)-quota j| < d :=
    not_le.mp (fun h => hDraw ⟨(j,none),h⟩)
  have hFreq (j : J) (k : ZMod n) :
      ‖setFourier (block j draw) k-(p j : ℂ)*setFourier base k‖ < 2*d :=
    not_le.mp (fun h => hDraw ⟨(j,some k),h⟩)
  have hDisj : Set.PairwiseDisjoint ((univ : Finset J) : Set J) (fun j => block j draw) := by
    intro i _ j _ hne
    exact disjoint_left.mpr (fun x hi hj => hne (Option.some.inj ((mem_filter.mp hi).2.symm.trans (mem_filter.mp hj).2)))
  obtain ⟨part,hPart,hSep,hChange⟩ := adjust_disjoint_quota_blocks univ base (fun j => block j draw)
    (fun _ _ => filter_subset _ _) hDisj quota hQuota
  refine ⟨part,fun j => hPart j (mem_univ _),fun i j h => hSep (mem_univ i) (mem_univ j) h,fun j k => ?_⟩
  have hDiff := (set_fourier_dist_le_symmDiff (part j) (block j draw) k).trans
    (show (((part j ∆ block j draw).card : ℕ) : ℝ) ≤ (((block j draw).card-quota j+(quota j-(block j draw).card) : ℕ) : ℝ)
      by exact_mod_cast hChange j (mem_univ _))
  rw [cast_quota_error] at hDiff
  have hM : ‖(p j : ℂ)*setFourier base k‖ = p j*‖setFourier base k‖ := by
    rw [norm_mul,Complex.norm_real,Real.norm_eq_abs,abs_of_nonneg (hP j)]
  calc
    _ = ‖(setFourier (part j) k-setFourier (block j draw) k)+
        ((setFourier (block j draw) k-(p j : ℂ)*setFourier base k)+(p j : ℂ)*setFourier base k)‖ := by congr 1; ring
    _ ≤ _ := (norm_add_le _ _).trans ((add_le_add hDiff (norm_add_le _ _)).trans (by
      rw [hM]
      linarith [hSize j,hFreq j k]))

end

end HarmoniousTrees.CompactDense
