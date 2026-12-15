module

public import HarmoniousTrees.Compact.StarCuts
public import HarmoniousTrees.Compact.StarPermutation

@[expose] public section

/-! The rounded star cuts determine a monotone assignment and a cyclic permutation. -/

open Finset
open scoped BigOperators

namespace HarmoniousTrees.CompactDense

noncomputable section

variable {n k : ℕ}

theorem exists_monotone_star_schedule (n : ℕ) (demand : Fin k → ℕ) (hPositive : 0 < ∑ i, demand i) :
    ∃ owner : Fin n → Fin k, Monotone owner ∧
      ∀ i, ((univ : Finset (Fin n)).filter (fun x => owner x=i)).card =
        starCut n demand (i.val+1)-starCut n demand i.val := by
  classical
  have hK : 0 < k := by
    by_contra! h
    have : k=0 := by omega
    subst k
    simp at hPositive
  let cut := starCut n demand
  have hMono := starCut_monotone n demand
  have hEnd : cut k = n := starCut_end n demand hPositive
  let witness (x : Fin n) : ∃ j : ℕ, x.val < cut (j+1) ∧ j < k := by
    refine ⟨k-1,?_,by omega⟩
    rw [show k-1+1=k by omega,hEnd]
    exact x.isLt
  let owner (x : Fin n) : Fin k := ⟨Nat.find (witness x),(Nat.find_spec (witness x)).2⟩
  have hRight (x : Fin n) : x.val < cut ((owner x).val+1) := (Nat.find_spec (witness x)).1
  have hLeft (x : Fin n) : cut (owner x).val ≤ x.val := by
    by_contra! h
    have hIndex : 0 < (owner x).val := by
      by_contra! hl
      have hz : (owner x).val=0 := by omega
      rw [hz,show cut 0=0 from starCut_zero n demand] at h
      omega
    have hSmaller : (owner x).val-1 < Nat.find (witness x) := by
      change (owner x).val-1 < (owner x).val
      omega
    refine Nat.find_min (witness x) hSmaller ⟨?_,Nat.lt_of_le_of_lt (Nat.sub_le _ _) (owner x).isLt⟩
    rwa [show (owner x).val-1+1=(owner x).val by omega]
  have hMon : Monotone owner := by
    intro x y h
    by_contra! h'
    have hi : (owner y).val+1 ≤ (owner x).val := by omega
    exact (hRight y).not_ge ((hMono hi).trans ((hLeft x).trans h))
  refine ⟨owner,hMon,fun i => ?_⟩
  have hRange (x : Fin n) : owner x=i ↔ cut i.val ≤ x.val ∧ x.val < cut (i.val+1) := by
    constructor
    · rintro rfl
      exact ⟨hLeft x,hRight x⟩
    · intro hx
      apply Fin.ext
      rcases lt_trichotomy (owner x).val i.val with hlt | he | hgt
      · exact ((hRight x).not_ge ((hMono (show (owner x).val+1 ≤ i.val by omega)).trans hx.1)).elim
      · exact he
      · exact (hx.2.not_ge ((hMono (show i.val+1 ≤ (owner x).val by omega)).trans (hLeft x))).elim
  let S := (univ : Finset (Fin n)).filter (fun x => owner x=i)
  have hImage : S.image Fin.val = Ico (cut i.val) (cut (i.val+1)) := by
    ext a
    rw [mem_image,mem_Ico]
    constructor
    · rintro ⟨x,hx,rfl⟩
      exact (hRange x).mp (mem_filter.mp hx).2
    · intro ha
      have hi := hMono (show i.val+1 ≤ k by have := i.isLt; omega)
      change cut (i.val+1) ≤ cut k at hi
      rw [hEnd] at hi
      let x : Fin n := ⟨a,ha.2.trans_le hi⟩
      exact ⟨x,mem_filter.mpr ⟨mem_univ _,(hRange x).mpr ha⟩,rfl⟩
  change S.card = _
  rw [← card_image_of_injective S Fin.val_injective,hImage,Nat.card_Ico]

theorem exists_star_quota_schedule (n : ℕ) (demand : Fin k → ℕ) (hPositive : 0 < ∑ i, demand i)
    (shift : Fin k → ℕ) (hShift : Monotone shift) (U : ℕ) (hBound : ∀ i, shift i ≤ U) :
    ∃ (owner : Fin n → Fin k) (π : Equiv.Perm (Fin n)),
      (∀ i, |(((((univ : Finset (Fin n)).filter (fun x => owner x=i)).card*(∑ j, demand j) : ℕ)) : ℤ)-
        (n : ℤ)*demand i| < ((∑ j, demand j : ℕ) : ℤ)) ∧
      (∀ x : Fin n, x.val+shift (owner x) < n → (π x).val = x.val+shift (owner x)) ∧
      ((univ : Finset (Fin n)).filter (fun x => n ≤ x.val+shift (owner x))).card ≤ U := by
  obtain ⟨owner,hOwner,hCard⟩ := exists_monotone_star_schedule n demand hPositive
  obtain ⟨π,hπ,hOver⟩ := exists_star_translation_permutation owner hOwner shift hShift U hBound
  refine ⟨owner,π,fun i => ?_,hπ,hOver⟩
  rw [hCard i]
  exact starCut_quota_error n demand hPositive i

end

end HarmoniousTrees.CompactDense
