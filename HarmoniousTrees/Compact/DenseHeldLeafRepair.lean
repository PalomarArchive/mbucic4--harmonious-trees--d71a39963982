module

public import HarmoniousTrees.Compact.DenseHeldLeaf

@[expose] public section

/-! Pick the held label and spare colour while allowing a coinciding label and colour. -/

open Finset
open scoped BigOperators Classical

namespace HarmoniousTrees.CompactDense

open DenseExact

noncomputable section

variable {n K : ℕ} [NeZero n]

theorem held_leaf_repair {p : ℝ} (draw : ZMod n → Fin 3) (hDraw : HeldLeafSuccess (K := K) p draw)
    (a b c₀ : ZMod n) (d : Fin K) (forbidden : Finset (ZMod n))
    (hRoom : ((forbidden.card*(3+K)+2*(1+K) : ℕ) : ℝ) ≤ (n : ℝ)*p^4/2) :
    ∃ x : ZMod n,
      let spare := c₀-((d.val : ZMod n)+1)*x
      (draw x=2 ∧ x ∉ forbidden) ∧ (draw (x+a)=2 ∧ x+a ∉ forbidden) ∧
        (draw (x+b)=2 ∧ x+b ∉ forbidden) ∧ (draw spare=2 ∧ spare ∉ forbidden) ∧
        spare ≠ x+a ∧ spare ≠ x+b := by
  let M : HeldLeafMenu n K := (a,b,c₀,d)
  let C := successfulTrials univ (heldLeafEvent M) draw
  let slope (_ : Fin 2) : ℤ := -((d.val : ℤ)+2)
  let shift : Fin 2 → ZMod n := ![c₀-a,c₀-b]
  have hC := hDraw M (mem_univ _)
  change (((univ : Finset (ZMod n)).card : ℝ)*p^4)/2 < (C.card : ℝ) at hC
  rw [card_univ,ZMod.card] at hC
  have hSlope : ∀ j ∈ (univ : Finset (Fin 2)), slope j ≠ 0 := by intro j _; dsimp [slope]; omega
  have hK (j : Fin 4) : heldLeafSlope M j ≠ 0 := by
    fin_cases j <;> norm_num [M,heldLeafSlope] <;> omega
  have hBudget : (∑ j : Fin 4, (heldLeafSlope M j).natAbs) ≤ 3+K := by
    rw [Fin.sum_univ_four]
    change (1 : ℤ).natAbs+(1 : ℤ).natAbs+(1 : ℤ).natAbs+(-((d.val : ℤ)+1)).natAbs ≤ 3+K
    rw [Int.natAbs_neg]
    have := d.isLt
    omega
  have hTests : (∑ j : Fin 2, (slope j).natAbs) ≤ 2*(1+K) := by
    rw [Fin.sum_univ_two]
    dsimp only [slope]
    simp only [Int.natAbs_neg]
    have := d.isLt
    omega
  have hCard : forbidden.card*(3+K)+2*(1+K) < C.card := by exact_mod_cast hRoom.trans_lt hC
  obtain ⟨x,hx,hFresh,hDifferent⟩ := choose_fresh_affine_trial (univ : Finset (Fin 4))
    (heldLeafSlope M) (heldLeafOffset M) (fun j _ => hK j) (univ : Finset (Fin 2)) slope shift hSlope C forbidden
    ((add_le_add (Nat.mul_le_mul_left _ hBudget) hTests).trans_lt hCard)
  have hEvent := ((mem_successfulTrials _ _ _ _).mp hx).2
  have hAt (j : Fin 4) : draw ((heldLeafSlope M j : ZMod n)*x+heldLeafOffset M j)=2 ∧
      (heldLeafSlope M j : ZMod n)*x+heldLeafOffset M j ∉ forbidden := by
    refine ⟨hEvent _ ?_,hFresh j (mem_univ _)⟩
    apply mem_biUnion.mpr
    exact ⟨j,mem_univ _,mem_image.mpr ⟨0,mem_singleton_self _,add_zero _⟩⟩
  let spare := c₀-((d.val : ZMod n)+1)*x
  have hSpare : (heldLeafSlope M 3 : ZMod n)*x+heldLeafOffset M 3=spare := by
    simp [heldLeafSlope,heldLeafOffset,M,spare]
    ring
  have hEq₀ : (slope 0 : ZMod n)*x+shift 0=spare-(x+a) := by simp [slope,shift,spare]; ring
  have hEq₁ : (slope 1 : ZMod n)*x+shift 1=spare-(x+b) := by simp [slope,shift,spare]; ring
  refine ⟨x,?_,?_,?_,?_,?_,?_⟩
  · simpa [M,heldLeafSlope,heldLeafOffset] using hAt 0
  · simpa [M,heldLeafSlope,heldLeafOffset] using hAt 1
  · simpa [M,heldLeafSlope,heldLeafOffset] using hAt 2
  · simpa only [hSpare] using hAt 3
  · exact sub_ne_zero.mp (hEq₀ ▸ hDifferent 0 (mem_univ _))
  · exact sub_ne_zero.mp (hEq₁ ▸ hDifferent 1 (mem_univ _))

end

end HarmoniousTrees.CompactDense
