module

public import HarmoniousTrees.Main
public import Mathlib.Combinatorics.SimpleGraph.DegreeSum

@[expose] public section

/-! Selecting the independent four-parent groups of the compact palette. -/

namespace HarmoniousTrees.Compact

open Finset
open scoped BigOperators

theorem palette_group_count (p D : ℕ) (hD : 0 < D) (hp : 64 * D ≤ p) :
    8 * (4 * D * (p / (32 * D))) ≤ p ∧ p ≤ 16 * (4 * D * (p / (32 * D))) := by
  let b := 32 * D
  let M := p / b
  have hb : 0 < b := by dsimp [b]; positivity
  have hP : 2 * b ≤ p := by dsimp [b]; linarith
  have hDiv : b * M + p % b = p := Nat.div_add_mod p b
  have hRem : p % b < b := Nat.mod_lt p hb
  have hM : 1 ≤ M := by
    exact (Nat.le_div_iff_mul_le hb).mpr (by simp only [one_mul]; omega)
  have hMul : b ≤ b * M := by simpa only [mul_one] using Nat.mul_le_mul_left b hM
  have h₁ : 8 * (4 * D * (p / (32 * D))) = b * M := by dsimp [b, M]; ring
  have h₂ : 16 * (4 * D * (p / (32 * D))) = b * M + b * M := by dsimp [b, M]; ring
  rw [h₁, h₂]
  omega

/-- In the marked forest, the first p parents (with the distinguished
vertex omitted) supply all required low-degree independent groups. -/
theorem exists_palette_type_groups {V : Type*} [Fintype V] [DecidableEq V] {G : SimpleGraph V}
    [DecidableRel G.Adj] (hG : G.IsAcyclic) (candidates : Finset V) {p D : ℕ}
    (hD : 0 < D) (hp : 64 * D ≤ p) (hCard : Fintype.card V ≤ 2 * p) (hCandidates : p ≤ candidates.card + 1) :
    ∃ group : (Fin D × Fin (p / (32 * D)) × Fin 4) ↪ V,
      (∀ j, group j ∈ candidates ∧ G.degree (group j) ≤ 8) ∧
      ∀ i j, ¬ G.Adj (group i) (group j) := by
  classical
  have hP : 4 ≤ p := by omega
  have hNE : candidates.Nonempty := card_pos.mp (by omega)
  let : Nonempty V := ⟨hNE.choose⟩
  have hEdgeCount : G.edgeFinset.card ≤ Fintype.card V := by
    have hForest := hG.ncard_edgeSet_add_one_le_card
    rw [← Set.ncard_coe_finset, SimpleGraph.coe_edgeFinset, ← Nat.card_eq_fintype_card]
    omega
  have hDegree : ∑ x, G.degree x ≤ 4 * p := by
    rw [G.sum_degrees_eq_twice_card_edges]
    omega
  let good := candidates.filter fun x => G.degree x ≤ 8
  let bad := candidates.filter fun x => 8 < G.degree x
  have hCount : good.card + bad.card = candidates.card := by
    simpa only [good, bad, not_le] using card_filter_add_card_filter_not (s := candidates) (fun x => G.degree x ≤ 8)
  have hBad : 9 * bad.card ≤ 4 * p := by
    calc
      _ = ∑ _x ∈ bad, 9 := by simp [Nat.mul_comm]
      _ ≤ ∑ x ∈ bad, G.degree x := sum_le_sum fun x hx => (mem_filter.mp hx).2
      _ ≤ ∑ x, G.degree x := sum_le_sum_of_subset_of_nonneg (subset_univ _) (fun _ _ _ => Nat.zero_le _)
      _ ≤ _ := hDegree
  let colouring := hG.coloringTwo
  let L := good.filter (fun x => colouring x = 0)
  let R := good.filter (fun x => colouring x ≠ 0)
  have hSplit : L.card + R.card = good.card :=
    card_filter_add_card_filter_not (s := good) (fun x => colouring x = 0)
  have hValue {x : V} (hx : x ∈ R) : colouring x = 1 := by
    have hne := (mem_filter.mp hx).2
    have hNot : (colouring x).val ≠ 0 := fun he => hne (Fin.ext he)
    have hTwo := (colouring x).isLt
    apply Fin.ext
    change (colouring x).val = 1
    omega
  let large := if L.card ≤ R.card then R else L
  have hLarge : 4 * D * (p / (32 * D)) ≤ large.card := by
    have h := (palette_group_count p D hD hp).1
    unfold large
    split_ifs <;> omega
  have hLargeGood : large ⊆ good := by
    unfold large
    split_ifs <;> exact filter_subset _ _
  have hIndependent (x y : V) (hx : x ∈ large) (hy : y ∈ large) : ¬ G.Adj x y := by
    intro hxy
    have hne := colouring.valid hxy
    by_cases h : L.card ≤ R.card
    · exact hne ((hValue (by simpa only [large, ite_eq_left h] using hx)).trans
        (hValue (by simpa only [large, ite_eq_left h] using hy)).symm)
    · have hx' : x ∈ L := by simpa only [large, ite_eq_right h] using hx
      have hy' : y ∈ L := by simpa only [large, ite_eq_right h] using hy
      exact hne ((mem_filter.mp hx').2.trans (mem_filter.mp hy').2.symm)
  obtain ⟨chosen, hSub, hChosen⟩ := exists_subset_card_eq hLarge
  have hIndices : Fintype.card (Fin D × Fin (p / (32 * D)) × Fin 4) = Fintype.card chosen := by
    rw [Fintype.card_coe, hChosen]
    simp only [Fintype.card_prod, Fintype.card_fin]
    ring
  let e := Fintype.equivOfCardEq hIndices
  let group := e.toEmbedding.trans (Function.Embedding.subtype fun x => x ∈ chosen)
  have hMember (i : Fin D × Fin (p / (32 * D)) × Fin 4) : group i ∈ large := hSub (e i).property
  exact ⟨group, fun i => mem_filter.mp (hLargeGood (hMember i)), fun i j => hIndependent _ _ (hMember i) (hMember j)⟩

end HarmoniousTrees.Compact
