module

public import HarmoniousTrees.Compact.HubPairs
public import HarmoniousTrees.BoundedSkeletonApply
public import HarmoniousTrees.Compact.OrdinaryQuotas
public import HarmoniousTrees.RankedGraphStep

@[expose] public section

/-! Choose one integer hub palette for a growing profile. The palette
depends only on the limits and works in both compact hub constructions. -/

namespace HarmoniousTrees.Compact

open BoundedSkeletonResidues
open scoped BigOperators

structure MultiHubLabels {k : ℕ} (lim : Fin k → ℝ) where
  root : Fin k
  positive : Fin k
  different : positive ≠ root
  label : Fin k → ℤ
  zero : label root = 0
  A : ℕ
  B : ℕ
  positiveShift : label positive = B
  stepB_pos : 0 < B
  stepA_lt : A < B
  step_coprime : Nat.Coprime A B
  negativeHub : Option (Fin k)
  negativeStep :
    (negativeHub = none ∧ A = 0 ∧ B = 1) ∨
    ∃ u, negativeHub = some u ∧ u ≠ root ∧ u ≠ positive ∧ label u = -(A:ℤ)
  negativeRange : ∀ j, j ≠ root → j ≠ positive → -(B:ℤ) < label j ∧ label j < 0
  negativeCount : k-2 ≤ B
  injective : Function.Injective label
  sumAvoids : ∀ {a b}, a ≠ root → b ≠ root → a ≠ b → ∀ c, label a+label b ≠ label c
  sumDistinct : ∀ {a b c d}, a ≠ root → b ≠ root → c ≠ root → d ≠ root → a ≠ b → c ≠ d →
    label a+label b = label c+label d → SameEndpoints (a,b) (c,d)
  displacement : 0 < ∑ j, (label j : ℝ)*lim j
  margin : 0 < (B:ℝ)*lim root-((B:ℝ)-1)*∑ j, (label j : ℝ)*lim j

private def splitVertex (s : ℕ) : Vertex s ≃ Fin 3 ⊕ Fin s where
  toFun
    | .hub => .inl 0
    | .u => .inl 1
    | .v => .inl 2
    | .ordinary i => .inr i
  invFun
    | .inl i => if i = 0 then .hub else if i = 1 then .u else .v
    | .inr i => .ordinary i
  left_inv := by intro c; cases c <;> rfl
  right_inv := by
    rintro (i | i)
    · fin_cases i <;> rfl
    · rfl

private theorem sum_vertex {s : ℕ} (f : Vertex s → ℝ) :
    (∑ c, f c) = f .hub + f .u + f .v + ∑ i : Fin s, f (.ordinary i) := by
  have h := (Equiv.sum_comp (splitVertex s).symm f).symm
  simpa [Fintype.sum_sum_type,Fin.sum_univ_three,splitVertex] using h

private theorem enough_negative_places (s : ℕ) : s+1 ≤ 2^s := by
  induction s with
  | zero => decide
  | succ s ih => rw [pow_succ]; omega

theorem exists_multi_hub_labels {k : ℕ} (lim : Fin k → ℝ) (hPos : ∀ j, 0 < lim j) (hk : 2 ≤ k) :
    Nonempty (MultiHubLabels lim) := by
  classical
  rcases (show k = 2 ∨ 3 ≤ k by omega) with hTwo|hThree
  · subst k
    let f : Fin 2 → ℤ := fun j => if j = 0 then 0 else 1
    refine ⟨⟨0,1,by decide,f,by simp [f],0,1,by simp [f],by decide,by decide,by decide,
      none,Or.inl ⟨rfl,rfl,rfl⟩,?_,by decide,?_,?_,?_,?_,?_⟩⟩
    · intro j h₀ h₁
      fin_cases j <;> contradiction
    · intro a b he
      fin_cases a <;> fin_cases b <;> first | rfl | (simp [f] at he)
    · intro a b ha hb hab c
      fin_cases a <;> fin_cases b <;> contradiction
    · intro a b c d ha hb hc hd hab hcd he
      fin_cases a <;> fin_cases b <;> contradiction
    · simpa [f,Fin.sum_univ_two] using hPos (1 : Fin 2)
    · simpa using hPos (0 : Fin 2)
  · let T : Finset (Fin k) := Finset.univ
    obtain ⟨g,hg,hMax⟩ := T.exists_max_image lim
      (Finset.card_pos.mp (by simpa [T] using (show 0 < k by omega)))
    have hErase : (T.erase g).card = k-1 := by simp [T]
    obtain ⟨u,hu,hMaxU⟩ := (T.erase g).exists_max_image lim
      (Finset.card_pos.mp (by rw [hErase]; omega))
    have hErase₂ : ((T.erase g).erase u).card = k-2 := by
      rw [Finset.card_erase_of_mem hu,hErase]
      omega
    obtain ⟨v,hv,_⟩ := ((T.erase g).erase u).exists_max_image lim
      (Finset.card_pos.mp (by rw [hErase₂]; omega))
    have hUG := (Finset.mem_erase.mp hu).1
    have hVU := (Finset.mem_erase.mp hv).1
    have hVG := (Finset.mem_erase.mp (Finset.mem_erase.mp hv).2).1
    obtain ⟨e,heG,heU,heV⟩ := exists_vertex_coding (n := k-3) g u v hUG.symm hVG.symm hVU.symm
      (by rw [Nat.card_fin]; omega)
    let weights (i : Fin (k-3)) := lim (e.symm (.ordinary i))
    obtain ⟨P⟩ := exists_hub_palette weights (hPos v)
      (hMaxU v (Finset.mem_erase.mp hv).2) (hMax u (Finset.mem_univ _)) (fun i => (hPos _).le)
    let f := P.label ∘ e
    let A := P.parameters.A.toNat
    let B := P.parameters.B.toNat
    have hA : (A:ℤ) = P.parameters.A := Int.toNat_of_nonneg P.parameters.A_pos.le
    have hB₀ := P.parameters.A_pos.trans P.parameters.B_gt
    have hB : (B:ℤ) = P.parameters.B := Int.toNat_of_nonneg hB₀.le
    have hBpos : 0 < B := by exact_mod_cast (hB.symm ▸ hB₀)
    have hh : A < B := by exact_mod_cast (show (A:ℤ) < (B:ℤ) by rw [hA,hB]; exact P.parameters.B_gt)
    have hCoprime : Nat.Coprime A B := by
      simpa [← hA,← hB] using Int.isCoprime_iff_nat_coprime.mp P.parameters.coprime
    have hF : Function.Injective f := P.label_injective.comp e.injective
    have hN₁ : k-2 ≤ B := by
      have hT : (1:ℤ) ≤ P.parameters.t := by have := P.parameters.t_pos; omega
      have hSmall := P.parameters.small
      have hStep := mul_le_mul_of_nonneg_left hT (by positivity : 0 ≤ ((2^(k-3):ℕ):ℤ))
      rw [mul_one] at hStep
      have hZ := (hStep.trans_lt hSmall).trans P.parameters.B_gt
      rw [← hB] at hZ
      have hNat : 2^(k-3) ≤ B := by exact_mod_cast hZ.le
      have hTwo := enough_negative_places (k-3)
      omega
    have hSum : (∑ j, (f j:ℝ)*lim j) =
        (P.parameters.B:ℝ)*lim v-(P.parameters.A:ℝ)*lim u+
          ∑ i : Fin (k-3), (P.ordinaryLabel i:ℝ)*weights i := by
      rw [← Equiv.sum_comp e.symm]
      simp only [f,Function.comp_apply,e.apply_symm_apply]
      rw [sum_vertex,P.label_zero,P.label_u,P.label_v]
      have eg : e.symm .hub = g := e.symm_apply_eq.mpr heG.symm
      have eu : e.symm .u = u := e.symm_apply_eq.mpr heU.symm
      have ev : e.symm .v = v := e.symm_apply_eq.mpr heV.symm
      simp only [eg,eu,ev,Int.cast_zero,zero_mul,zero_add,Int.cast_neg,P.label_ordinary,weights]
      ring
    have hPosSum : 0 < ∑ j, (f j:ℝ)*lim j := hSum.symm ▸ P.displacement.1
    have hUpper : (∑ j, (f j:ℝ)*lim j) ≤ lim g :=
      hSum.symm ▸ (P.displacement.2.1.trans P.displacement.2.2)
    have hMargin : 0 < (B:ℝ)*lim g-((B:ℝ)-1)*∑ j, (f j:ℝ)*lim j := by
      have hFac : 0 ≤ (B:ℝ)-1 := by exact_mod_cast (show (0:ℤ) ≤ (B:ℤ)-1 by omega)
      linarith [mul_le_mul_of_nonneg_left hUpper hFac,hPos g]
    refine ⟨⟨g,v,hVG,f,by simp [f,heG],A,B,by simp [f,heV,hB],hBpos,hh,hCoprime,
      some u,Or.inr ⟨u,rfl,hUG,hVU.symm,by simp [f,heU,hA]⟩,?_,hN₁,hF,?_,?_,hPosSum,hMargin⟩⟩
    · intro j hjg hjv
      cases he : e j with
      | hub => exact (hjg (e.injective (he.trans heG.symm))).elim
      | u =>
        change -(B:ℤ) < P.label (e j) ∧ P.label (e j) < 0
        rw [he,P.label_u,hB]
        exact ⟨by linarith [P.parameters.B_gt], by linarith [P.parameters.A_pos]⟩
      | v => exact (hjv (e.injective (he.trans heV.symm))).elim
      | ordinary i =>
        change -(B:ℤ) < P.label (e j) ∧ P.label (e j) < 0
        rw [he,P.label_ordinary,hB]
        exact ⟨by linarith [(P.ordinary_range i).1,P.parameters.B_gt],(P.ordinary_range i).2⟩
    · intro a b ha hb hab c
      exact P.off_hub_sum_avoids_labels (fun h => ha (e.injective (h.trans heG.symm)))
        (fun h => hb (e.injective (h.trans heG.symm))) (e.injective.ne hab) _
    · intro a b c d ha hb hc hd hab hcd h
      rcases P.pair_sums_distinct (e.injective.ne hab) (e.injective.ne hcd) h with h|h
      · exact Or.inl ⟨e.injective h.1,e.injective h.2⟩
      · exact Or.inr ⟨e.injective h.1,e.injective h.2⟩

end HarmoniousTrees.Compact
