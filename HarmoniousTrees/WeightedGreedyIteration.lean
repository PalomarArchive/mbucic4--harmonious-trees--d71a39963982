module

public import HarmoniousTrees.WeightedGreedyPotential

@[expose] public section

/-! Iterate the weighted greedy estimate down to the prescribed remainder size. -/

open Finset
open scoped BigOperators

namespace HarmoniousTrees.WeightedGreedy

variable {V : Type*} [Fintype V] [DecidableEq V]

noncomputable section

structure State.SupportedMatching (A : State V) (M : Finset (Edge V)) : Prop where
  positive : ∀ e ∈ M, 0 < A.weight e
  distinct : ∀ i, Set.InjOn (fun e : Edge V => e i) (M : Set (Edge V))

theorem State.SupportedMatching.insert_of_erase {A : State V} {e : Edge V} {M : Finset (Edge V)}
    (hM : (A.erase e).SupportedMatching M) (he : 0 < A.weight e) :
    A.SupportedMatching (insert e M) ∧ (insert e M).card = M.card+1 := by
  have hAvoid (f : Edge V) (hf : f ∈ M) (i : Fin 3) : f i ≠ e i :=
    (mem_erase.1 ((A.erase e).support f (hM.positive f hf) i)).1
  have hFresh : e ∉ M := fun h => hAvoid e h 0 rfl
  refine ⟨⟨?_, ?_⟩, card_insert_of_notMem hFresh⟩
  · intro f hf
    rcases mem_insert.1 hf with rfl | hf
    · exact he
    · exact (hM.positive f hf).trans_le (A.erase_weight_le e f)
  · intro i f hf g hg hfg
    change f ∈ insert e M at hf
    change g ∈ insert e M at hg
    rcases mem_insert.1 hf with hfe | hf
    · subst f
      rcases mem_insert.1 hg with hge | hg
      · exact hge.symm
      · exact (hAvoid g hg i hfg.symm).elim
    · rcases mem_insert.1 hg with hge | hg
      · subst g
        exact (hAvoid f hf i hfg).elim
      · exact hM.distinct i hf hg hfg

private theorem step_scale {u : ℝ} (hu : 1 < u) : (u-1)^8*(1+8/u) ≤ u^8 := by
  let a := u-1
  have ha : 0 < a := sub_pos.2 hu
  have huPos : 0 < u := by linarith
  have hDiv : 8/u ≤ (8 : ℝ)*a⁻¹ := by
    rw [div_eq_mul_inv (8 : ℝ) u]
    exact mul_le_mul_of_nonneg_left (inv_anti₀ ha (by dsimp [a]; linarith)) (by norm_num)
  have hPower : 1 + 8*a⁻¹ ≤ (1+a⁻¹)^8 := by
    have hInv : (-2 : ℝ) ≤ a⁻¹ := (by norm_num : (-2 : ℝ) ≤ 0).trans (inv_nonneg.mpr ha.le)
    simpa only [Nat.cast_ofNat] using one_add_mul_le_pow hInv 8
  change a^8*(1+8/u) ≤ u^8
  calc
    _ ≤ a^8*(1+8*a⁻¹) := mul_le_mul_of_nonneg_left (add_le_add_right hDiv 1) (by positivity)
    _ ≤ a^8*(1+a⁻¹)^8 := mul_le_mul_of_nonneg_left hPower (by positivity)
    _ = u^8 := by
      rw [← mul_pow, mul_add, mul_one, mul_inv_cancel₀ ha.ne']
      simp [a]

private theorem scale_error_normalization (n u : ℕ) (hn : 0 < n) :
    (u : ℝ)^8 * ((u : ℝ)*(targetDegree n u)^2/2) = (u : ℝ)^13/(2*(n : ℝ)^2) := by
  have hnReal : (n : ℝ) ≠ 0 := by exact_mod_cast hn.ne'
  unfold targetDegree
  field_simp [hnReal]

set_option maxHeartbeats 700000 in
/-- A sufficient initial potential bound for a supported matching which misses
exactly `cutoff` vertices of each part. -/
theorem State.greedy_to_cutoff (initial : State V) {n s cutoff : ℕ}
    (hCut : 0 < cutoff) (hCS : cutoff ≤ s) (hSN : s ≤ n)
    (hParts : ∀ i, (initial.parts i).card = s) {r : ℝ} (hr : 1 ≤ r)
    (hCodegree : ∀ x y : Vertex V, x.1 ≠ y.1 → initial.codegree x y ≤ r)
    (hInit : (s : ℝ)^8 * (initial.error (targetDegree n s) + 100*r*targetDegree n s*(s : ℝ)) ≤
      (cutoff : ℝ)^13/(2*(n : ℝ)^2)) :
    ∃ M : Finset (Edge V), initial.SupportedMatching M ∧ M.card = s-cutoff := by
  let D := targetDegree n s
  let budget (u : ℕ) : ℝ := (s : ℝ)^8 * (initial.error D + 100*r*D*((s-u : ℕ) : ℝ))
  have hn : 0 < n := (hCut.trans_le hCS).trans_le hSN
  have hDR : 0 ≤ D := by unfold D targetDegree; positivity
  have hrR : 0 ≤ r := by linarith
  have hBudget (u : ℕ) (hu : cutoff ≤ u) : budget u ≤ (u : ℝ)^8 * ((u : ℝ)*(targetDegree n u)^2/2) := by
    rw [scale_error_normalization n u hn]
    apply le_trans _ (div_le_div_of_nonneg_right
      (pow_le_pow_left₀ (Nat.cast_nonneg cutoff) (by exact_mod_cast hu) 13) (by positivity))
    apply le_trans _ hInit
    unfold budget
    gcongr
    exact_mod_cast Nat.sub_le s u
  have finish : ∀ u : ℕ, cutoff ≤ u → u ≤ s → ∀ A : State V,
      (∀ i, (A.parts i).card = u) →
      (∀ x y : Vertex V, x.1 ≠ y.1 → A.codegree x y ≤ r) →
      (u : ℝ)^8 * A.error (targetDegree n u) ≤ budget u →
      ∃ M : Finset (Edge V), A.SupportedMatching M ∧ M.card = u-cutoff := by
    intro u
    induction u using Nat.strong_induction_on with
    | ind u ih =>
      intro hCutU hUS A hPartU hCodeU hEnergy
      by_cases heq : u = cutoff
      · exact ⟨∅, ⟨by simp, fun i => by simp [Set.InjOn]⟩, by simp [heq]⟩
      have hu : 0 < u := hCut.trans_le hCutU
      have huTwo : 1 < u := by omega
      have hUReal : 0 < (u : ℝ) := by exact_mod_cast hu
      have hUN : u ≤ n := hUS.trans hSN
      let d := targetDegree n u
      have hD : d ≤ D := div_le_div_of_nonneg_right
        (pow_le_pow_left₀ (Nat.cast_nonneg u) (by exact_mod_cast hUS) 2) (by positivity)
      have hdR : 0 ≤ d := by unfold d targetDegree; positivity
      have hErr : A.error d ≤ (u : ℝ)*d^2/2 :=
        le_of_mul_le_mul_left (hEnergy.trans (hBudget u hCutU)) (by positivity)
      obtain ⟨e, he, hStep⟩ := A.greedy_step hu hUN hPartU hr hCodeU hErr
      have hNewParts (i : Fin 3) : ((A.erase e).parts i).card = u-1 := by
        rw [A.erase_parts_card e he, hPartU]
      have hNewCodes (x y : Vertex V) (hxy : x.1 ≠ y.1) : (A.erase e).codegree x y ≤ r :=
        (A.erase_codegree_le e x y).trans (hCodeU x y hxy)
      have hScale : ((u-1 : ℕ) : ℝ)^8*(1+8/(u : ℝ)) ≤ (u : ℝ)^8 := by
        rw [Nat.cast_sub hu, Nat.cast_one]
        exact step_scale (by exact_mod_cast huTwo)
      have hTerm : ((u-1 : ℕ) : ℝ)^8*(100*r*d) ≤ (s : ℝ)^8*(100*r*D) := by
        gcongr
        exact_mod_cast (Nat.sub_le u 1).trans hUS
      have hNewEnergy : ((u-1 : ℕ) : ℝ)^8 * (A.erase e).error (targetDegree n (u-1)) ≤ budget (u-1) := by
        calc
          _ ≤ ((u-1 : ℕ) : ℝ)^8*((1+8/(u : ℝ))*A.error d + 100*r*d) :=
            mul_le_mul_of_nonneg_left hStep (by positivity)
          _ ≤ (u : ℝ)^8*A.error d + (s : ℝ)^8*(100*r*D) := by
            rw [mul_add, ← mul_assoc]
            exact add_le_add (mul_le_mul_of_nonneg_right hScale (A.error_nonneg d)) hTerm
          _ ≤ budget u + (s : ℝ)^8*(100*r*D) := add_le_add hEnergy le_rfl
          _ = _ := by
            unfold budget
            rw [show s-(u-1) = (s-u)+1 by omega, Nat.cast_add, Nat.cast_one]
            ring
      obtain ⟨M, hM, hCard⟩ := ih (u-1) (by omega) (by omega) (by omega) (A.erase e) hNewParts hNewCodes hNewEnergy
      obtain ⟨hMatch, hMatchCard⟩ := hM.insert_of_erase he
      exact ⟨insert e M, hMatch, by omega⟩
  exact finish s hCS le_rfl initial hParts hCodegree (by simp [budget, D])

/-- The normalised initial error condition in the compact manuscript. -/
theorem State.greedy_to_cutoff_normalized (A : State V) {n s cutoff : ℕ}
    (hCut : 0 < cutoff) (hCS : cutoff ≤ s) (hSN : s ≤ n)
    (hParts : ∀ i, (A.parts i).card = s) {r : ℝ} (hr : 1 ≤ r)
    (hCodegree : ∀ x y : Vertex V, x.1 ≠ y.1 → A.codegree x y ≤ r)
    (hInit : ((s : ℝ)/(cutoff : ℝ))^13 *
      (A.error (targetDegree n s)/((s : ℝ)*(targetDegree n s)^2) + 100*r/targetDegree n s) ≤ 1/2) :
    ∃ M : Finset (Edge V), A.SupportedMatching M ∧ M.card = s-cutoff := by
  have hPosS : 0 < (s : ℝ) := by exact_mod_cast hCut.trans_le hCS
  have hPosN : 0 < (n : ℝ) := by exact_mod_cast (hCut.trans_le hCS).trans_le hSN
  have hPosC : 0 < (cutoff : ℝ) := by exact_mod_cast hCut
  apply A.greedy_to_cutoff hCut hCS hSN hParts hr hCodegree
  have hMul := mul_le_mul_of_nonneg_left hInit (show 0 ≤ (cutoff : ℝ)^13/(n : ℝ)^2 by positivity)
  convert hMul using 1 <;>
    (try unfold targetDegree) <;> field_simp [hPosS.ne', hPosN.ne', hPosC.ne']

end

end HarmoniousTrees.WeightedGreedy
