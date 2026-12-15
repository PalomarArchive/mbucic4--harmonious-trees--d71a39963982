module

public import HarmoniousTrees.HallPaigeApprox

@[expose] public section

open Finset
open scoped BigOperators

namespace HarmoniousTrees.HallPaige

open DenseExact

def zeroSumEdges {G : Type*} [Fintype G] [DecidableEq G] [AddCommGroup G] (A : Triple G) : Finset (Edge G) :=
  univ.filter (fun e => (∑ i, e i) = 0 ∧ ∀ i, e i ∈ A i)

theorem zeroSum_linear {G : Type*} [AddCommGroup G]
    {e f : Edge G} (he : ∑ i, e i = 0) (hf : ∑ i, f i = 0)
    {i j : Fin 3} (hij : i ≠ j) (hi : e i = f i) (hj : e j = f j) : e = f := by
  rw [Fin.sum_univ_three] at he hf
  have hTotal := he.trans hf.symm
  have h01 (h0 : e 0 = f 0) (h1 : e 1 = f 1) : e 2 = f 2 := by
    rw [h0, h1] at hTotal
    exact add_left_cancel hTotal
  have h02 (h0 : e 0 = f 0) (h2 : e 2 = f 2) : e 1 = f 1 := by
    rw [h0, h2] at hTotal
    exact add_left_cancel (add_right_cancel hTotal)
  have h12 (h1 : e 1 = f 1) (h2 : e 2 = f 2) : e 0 = f 0 := by
    rw [h1, h2] at hTotal
    exact add_right_cancel (add_right_cancel hTotal)
  funext k
  fin_cases i <;> fin_cases j
  all_goals first | exact (hij rfl).elim | skip
  all_goals
    fin_cases k <;> (
      first
      | exact hi
      | exact hj
      | exact h01 hi hj
      | exact h01 hj hi
      | exact h02 hi hj
      | exact h02 hj hi
      | exact h12 hi hj
      | exact h12 hj hi)

def zeroSumDegree {G : Type*} [Fintype G] [DecidableEq G] [AddCommGroup G]
    (A : Triple G) (i : Fin 3) (x : G) : ℕ :=
  ((zeroSumEdges A).filter (fun e => e i = x)).card

theorem edge_count_from_degree {G : Type*} [Fintype G] [DecidableEq G] [AddCommGroup G]
    (A : Triple G) (i : Fin 3) : (∑ x ∈ A i, zeroSumDegree A i x) = (zeroSumEdges A).card := by
  unfold zeroSumDegree
  rw [Finset.sum_card_fiberwise_eq_card_filter]
  congr 1
  exact Finset.filter_eq_self.2 (fun e he => (Finset.mem_filter.1 he).2.2 i)

def EdgeColoring {G : Type*} [Fintype G] [DecidableEq G] [AddCommGroup G]
    (A : Triple G) {K : ℕ} (color : Edge G → Fin K) : Prop :=
  ∀ e ∈ zeroSumEdges A, ∀ f ∈ zeroSumEdges A, ∀ i : Fin 3, e i = f i → color e = color f → e = f

theorem large_color_class {G : Type*} [Fintype G] [DecidableEq G] [AddCommGroup G]
    {A : Triple G} {K : ℕ} [NeZero K] {color : Edge G → Fin K} (hColor : EdgeColoring A color) :
    ∃ M : Finset (Edge G), Matching M ∧ (∀ i, covered M i ⊆ A i) ∧
      (zeroSumEdges A).card ≤ K*M.card := by
  classical
  let F (c : Fin K) := (zeroSumEdges A).filter (fun e => color e = c)
  obtain ⟨c, -, hMax⟩ := Finset.exists_max_image (univ : Finset (Fin K)) (fun c => (F c).card) Finset.univ_nonempty
  refine ⟨F c, ⟨?_, ?_⟩, ?_, ?_⟩
  · intro e he
    exact (mem_filter.1 (mem_filter.1 he).1).2.1
  · intro i e he f hf hEq
    have hE := mem_filter.1 he
    have hF := mem_filter.1 hf
    exact hColor e hE.1 f hF.1 i hEq (hE.2.trans hF.2.symm)
  · intro i x hx
    obtain ⟨e, he, rfl⟩ := mem_image.1 hx
    exact (mem_filter.1 (mem_filter.1 he).1).2.2 i
  · calc
      _ = ∑ c : Fin K, (F c).card := by
        dsimp only [F]
        rw [Finset.sum_card_fiberwise_eq_card_filter]
        simp
      _ ≤ ∑ _ : Fin K, (F c).card := Finset.sum_le_sum hMax
      _ = _ := by simp

theorem uncovered_eq_of_matching {G : Type*} [DecidableEq G] [AddCommGroup G]
    {A : Triple G} {M : Finset (Edge G)} (hM : Matching M) (hSub : ∀ i, covered M i ⊆ A i) :
    tripleSize (fun i => A i \ covered M i) + 3*M.card = tripleSize A := by
  have hCard (i : Fin 3) : (A i \ covered M i).card + M.card = (A i).card := by
    rw [← hM.card_covered i, Finset.card_sdiff_add_card_eq_card (hSub i)]
  calc
    _ = ∑ i, ((A i \ covered M i).card + M.card) := by
      rw [sum_add_distrib]
      simp [tripleSize]
    _ = _ := Finset.sum_congr rfl (fun i _ => hCard i)

/-- The coloring-route bound in Lemma 3.4, isolating the edge-coloring
theorem from the finite matching and coverage arithmetic. -/
theorem approximate_of_edge_coloring {G : Type*} [Fintype G] [DecidableEq G] [AddCommGroup G]
    {A : Triple G} {K q error : ℕ} [NeZero K] {color : Edge G → Fin K}
    (hColor : EdgeColoring A color) (hDensity : K*q ≤ (zeroSumEdges A).card)
    (hNeed : tripleSize A ≤ 3*q+error) : ApproximateMatching A error := by
  obtain ⟨M, hM, hSub, hSize⟩ := large_color_class hColor
  have hK : 0 < K := Nat.pos_of_ne_zero (NeZero.ne K)
  have hLower : q ≤ M.card := Nat.le_of_mul_le_mul_left (hDensity.trans hSize) hK
  have hCover := uncovered_eq_of_matching hM hSub
  exact ⟨M, hM, hSub, by omega⟩

end HarmoniousTrees.HallPaige
