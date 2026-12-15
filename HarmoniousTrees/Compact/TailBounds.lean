module

public import HarmoniousTrees.Compact.SavedTail

@[expose] public section

/-! Bounds for the final bounded set of descendants, uniform in the
orders chosen for them and in the number of previously assigned rows. -/

namespace HarmoniousTrees.Compact.PartialRows

theorem saved_tail_linear (a : ℤ) (ha : 0 ≤ a) (N C : ℕ) :
    ∃ E : ℕ, ∀ (h m : ℕ) (K : ℤ), 0 < h → m ≤ N → 0 ≤ K → K ≤ (C:ℤ)*h →
      savedTailQuota a K m ≤ E*h ∧ savedTailCap a K m ≤ (E:ℤ)*h := by
  induction N generalizing C with
  | zero =>
    refine ⟨C,?_⟩
    intro h m K hh hm hK hi
    obtain rfl := Nat.eq_zero_of_le_zero hm
    exact ⟨Nat.zero_le _,hi⟩
  | succ n ih =>
    let D := 2*C+a.toNat+1
    obtain ⟨F,hF⟩ := ih D
    refine ⟨D+F,?_⟩
    intro h m K hh hm hK hi
    have hd : 2*K+a+1 ≤ (D:ℤ)*h := by
      have hMul := mul_le_mul_of_nonneg_left (show (1:ℤ) ≤ h by omega) ha
      have h1 : (1:ℤ) ≤ h := by omega
      dsimp [D]
      push_cast
      rw [Int.toNat_of_nonneg ha]
      linarith
    have hD : ((D+F:ℕ):ℤ)*h = (D:ℤ)*h+(F:ℤ)*h := by rw [Nat.cast_add,add_mul]
    rw [hD,Nat.add_mul]
    cases m with
    | zero =>
      have : 0 ≤ (F:ℤ)*h := by positivity
      exact ⟨Nat.zero_le _,show K ≤ _ by omega⟩
    | succ m =>
      obtain ⟨hq,hc⟩ := hF h m (2*K+a+1) hh (by omega) (by omega) hd
      have hAdd : (K+a).toNat ≤ D*h := by
        have : K+a ≤ ((D*h:ℕ):ℤ) := by rw [Nat.cast_mul]; omega
        omega
      exact ⟨Nat.add_le_add hAdd hq,hc.trans (le_add_of_nonneg_left (by positivity))⟩

end HarmoniousTrees.Compact.PartialRows
