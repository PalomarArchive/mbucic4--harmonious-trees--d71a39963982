module

public import HarmoniousTrees.Compact.ClosingBudget

@[expose] public section

/-! The common bound for a layer is linear in the occupied-vertex count
and the bound carried forward from earlier layers. -/

namespace HarmoniousTrees.Compact

private def GrowthBound (f : ℕ → ℤ → ℤ) : Prop :=
  ∃ K : ℤ, 0 ≤ K ∧ ∀ n H, 0 ≤ H → f n H ≤ K*((n:ℤ)+H+1)

private theorem growth_const (a : ℤ) : GrowthBound (fun _ _ => a) := by
  refine ⟨|a|,abs_nonneg _,fun n H h => (le_abs_self _).trans ?_⟩
  exact le_mul_of_one_le_right (abs_nonneg _) (by linarith [show 0 ≤ (n:ℤ) by positivity])

private theorem growth_count : GrowthBound (fun n _ => (n:ℤ)) :=
  ⟨1,by decide,fun n H h => by rw [one_mul]; linarith⟩

private theorem growth_height : GrowthBound (fun _ H => H) :=
  ⟨1,by decide,fun n H h => by rw [one_mul]; linarith [show 0 ≤ (n:ℤ) by positivity]⟩

private theorem growth_add {f g : ℕ → ℤ → ℤ} (hf : GrowthBound f) (hg : GrowthBound g) :
    GrowthBound (fun n H => f n H+g n H) := by
  obtain ⟨K,hK,hf⟩ := hf
  obtain ⟨L,hL,hg⟩ := hg
  exact ⟨K+L,add_nonneg hK hL,fun n H h =>
    (add_le_add (hf n H h) (hg n H h)).trans_eq (add_mul _ _ _).symm⟩

private theorem growth_mul {f : ℕ → ℤ → ℤ} (a : ℤ) (ha : 0 ≤ a) (hf : GrowthBound f) :
    GrowthBound (fun n H => a*f n H) := by
  obtain ⟨K,hK,hf⟩ := hf
  exact ⟨a*K,mul_nonneg ha hK,fun n H h =>
    (mul_le_mul_of_nonneg_left (hf n H h) ha).trans_eq (mul_assoc _ _ _).symm⟩

private theorem growth_max {f g : ℕ → ℤ → ℤ} (hf : GrowthBound f) (hg : GrowthBound g) :
    GrowthBound (fun n H => max (f n H) (g n H)) := by
  obtain ⟨K,hK,hf⟩ := hf
  obtain ⟨L,hL,hg⟩ := hg
  refine ⟨max K L,hK.trans (le_max_left _ _),fun n H h => ?_⟩
  have hN : 0 ≤ (n:ℤ)+H+1 := by positivity
  exact max_le ((hf n H h).trans (mul_le_mul_of_nonneg_right (le_max_left _ _) hN))
    ((hg n H h).trans (mul_le_mul_of_nonneg_right (le_max_right _ _) hN))

theorem closingLayerCap_linear (M : ℕ) :
    ∃ K : ℤ, 0 ≤ K ∧ ∀ n H, 0 ≤ H → closingLayerCap n M H ≤ K*((n:ℤ)+H+1) := by
  let m : ℤ := M
  let C := fun n H => IntegralClosing.uniformCoordinateCap M H (n+M)
  let W := fun n H => C n H+m*H
  let X := fun n H => C n H+m+m*W n H+H
  have hm : 0 ≤ m := by positivity
  have hC : GrowthBound C := by
    have hAffine : GrowthBound (fun n _ => 2*m*(m+((n:ℤ)+m))+1) :=
      growth_add (growth_mul _ (by positivity) (growth_add (growth_const _)
        (growth_add growth_count (growth_const _)))) (growth_const _)
    have hBoth := growth_add (growth_mul (m+2) (by positivity) growth_height)
      (growth_mul (m^3) (by positivity) hAffine)
    simpa only [C,IntegralClosing.uniformCoordinateCap,Nat.cast_add,Nat.cast_mul,
      Nat.cast_one,Nat.cast_ofNat,m] using hBoth
  have hW : GrowthBound W := growth_add hC (growth_mul m hm growth_height)
  have hX : GrowthBound X :=
    growth_add (growth_add (growth_add hC (growth_const m)) (growth_mul m hm hW)) growth_height
  have hSigned := growth_max
    (growth_add (growth_add (growth_mul m hm hW) (growth_mul m hm hX)) growth_height)
    (growth_max (growth_add hC (growth_max (growth_mul m hm growth_height) (growth_const m)))
      (growth_add growth_height hX))
  have hCycles := growth_add (growth_add (growth_mul m hm (growth_add growth_count (growth_const m)))
    (growth_const 1)) (growth_mul m hm growth_height)
  have hAux := growth_add (growth_mul 5 (by decide) (growth_add
    (growth_mul 20 (by decide) (growth_add (growth_add (growth_add (growth_const 10) growth_count)
      (growth_const 24)) (growth_const (2*m)))) (growth_const 1)))
    (growth_mul 6 (by decide) (growth_add (growth_add (growth_mul 2 (by decide) growth_height) hX) hW))
  have h := growth_max hSigned (growth_max hCycles hAux)
  unfold GrowthBound at h
  simpa only [closingLayerCap,Nat.cast_add,Nat.cast_mul,Nat.cast_one,Nat.cast_ofNat,C,W,X,m] using h

end HarmoniousTrees.Compact
