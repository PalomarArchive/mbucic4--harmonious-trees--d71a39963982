module

public import HarmoniousTrees.Compact.BranchRepaired
public import HarmoniousTrees.Compact.LayerGrowth

@[expose] public section

/-! The repaired table and each fixed number of layers have uniform
linear height in the off-hub vertex count. -/

namespace HarmoniousTrees.Compact.HubProfile.InitialOrdinaryTable

theorem branchCost_nonneg (K h r : ℕ) {C : ℤ} (hc : 0 ≤ C) : 0 ≤ branchCost K h r C := by
  unfold branchCost
  apply le_max_of_le_left
  positivity

theorem branchCost_linear (K B : ℕ) :
    ∃ E : ℕ, ∀ h n r : ℕ, 0 < h → n ≤ h → r ≤ h+1 →
      branchCost K n r (((5*B)*h+1 : ℕ):ℤ) ≤ (E:ℤ)*h := by
  let b := 2*(22*14+1)+5*(5*B+1)
  let k := 1+2*(8*K)
  let a := 2*k*(k+4)+1
  refine ⟨b+(a+b+b+8*K*b+8*K*b),?_⟩
  intro h n r hh hn hr
  let e := 2*((22*(11+n+r)+1 : ℕ):ℤ)+5*(((5*B)*h+1 : ℕ):ℤ)
  have he : e ≤ (b:ℤ)*h := by
    dsimp [e,b]
    push_cast
    have h₁ : 1 ≤ (h:ℤ) := by omega
    have h₂ : (n:ℤ) ≤ h := by omega
    have h₃ : (r:ℤ) ≤ (h:ℤ)+1 := by omega
    linarith
  have ha : 2*k*(k+n+r+1)+1 ≤ a*h := by
    have h₁ : k+n+r+1 ≤ (k+4)*h := by
      have hk : k ≤ k*h := Nat.le_mul_of_pos_right k hh
      rw [Nat.add_mul]
      omega
    dsimp [a]
    rw [Nat.add_mul,Nat.one_mul,Nat.mul_assoc (2*k)]
    exact Nat.add_le_add (Nat.mul_le_mul_left _ h₁) hh
  have ha' : ((2*k*(k+n+r+1)+1 : ℕ):ℤ) ≤ (a:ℤ)*h := by exact_mod_cast ha
  have hk := mul_le_mul_of_nonneg_left he (show (0:ℤ) ≤ (↑(8*K : ℕ):ℤ) by positivity)
  change max e (((2*k*(k+n+r+1)+1 : ℕ):ℤ)+e+e+((8*K:ℕ):ℤ)*e+((8*K:ℕ):ℤ)*e) ≤ _
  have h0 : (0:ℤ) ≤ (b:ℤ)*h := by positivity
  have h1 : (0:ℤ) ≤ (a:ℤ)*h := by positivity
  have h2 : (0:ℤ) ≤ (↑(8*K:ℕ):ℤ)*((b:ℤ)*h) := by positivity
  push_cast at hk h2 ⊢
  apply max_le <;> linarith

theorem branchFullHeight_linear (K B M levels D E : ℕ) (A Z c : ℤ) (hc : 0 ≤ c) :
    ∃ F : ℕ, ∀ (h n r m : ℕ), 0 < h → n ≤ h → r ≤ h+1 → m ≤ D*h →
      let H := branchCost K n r (((5*B)*h+1 : ℕ):ℤ)
      let L := layerHeight m (8*K+2^(8*K)) M A Z c H levels
      L+((2*(m+h) : ℕ):ℤ)+c^levels*((E*h:ℕ):ℤ) ≤ (F:ℤ)*h := by
  obtain ⟨C,hC⟩ := branchCost_linear K B
  obtain ⟨G,hG⟩ := layerHeight_linear (8*K+2^(8*K)) M D C A Z c hc levels
  refine ⟨G+2*(D+1)+c.toNat^levels*E,?_⟩
  intro h n r m hh hn hr hm H L
  have hL : L ≤ (G:ℤ)*h := hG h m H hh hm (branchCost_nonneg _ _ _ (by positivity)) (hC h n r hh hn hr)
  have hm' : (m:ℤ) ≤ (D:ℤ)*h := by exact_mod_cast hm
  push_cast
  rw [Int.toNat_of_nonneg hc]
  linarith

end HarmoniousTrees.Compact.HubProfile.InitialOrdinaryTable
