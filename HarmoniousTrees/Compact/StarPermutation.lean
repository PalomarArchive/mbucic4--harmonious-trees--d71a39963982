module

public import Mathlib.Logic.Equiv.Finset
public import Mathlib.Data.Finset.Card
public import Mathlib.Tactic

@[expose] public section

/-! Consecutive star blocks give an injective partial translation with bounded overflow. -/

open Finset

namespace HarmoniousTrees.CompactDense

noncomputable section

theorem exists_star_translation_permutation {n k : ℕ}
    (owner : Fin n → Fin k) (hOwner : Monotone owner)
    (shift : Fin k → ℕ) (hShift : Monotone shift) (U : ℕ) (hBound : ∀ i, shift i ≤ U) :
    ∃ π : Equiv.Perm (Fin n),
      (∀ x : Fin n, x.val+shift (owner x) < n → (π x).val = x.val+shift (owner x)) ∧
      ((univ : Finset (Fin n)).filter (fun x => n ≤ x.val+shift (owner x))).card ≤ U := by
  classical
  let good : Set (Fin n) := {x | x.val+shift (owner x)<n}
  let f (x : Fin n) : Fin n := ⟨(x.val+shift (owner x))%n,Nat.mod_lt _ (Nat.zero_lt_of_lt x.isLt)⟩
  have hF (x : Fin n) (hx : x ∈ good) : (f x).val = x.val+shift (owner x) := Nat.mod_eq_of_lt hx
  have hStrict {x y : Fin n} (h : x < y) : x.val+shift (owner x) < y.val+shift (owner y) :=
    Nat.add_lt_add_of_lt_of_le h (hShift (hOwner h.le))
  have hInj : Set.InjOn f good := by
    intro x hx y hy he
    have h := congrArg Fin.val he
    rw [hF x hx,hF y hy] at h
    rcases lt_trichotomy x y with hlt | rfl | hgt
    · exact ((hStrict hlt).ne h).elim
    · rfl
    · exact ((hStrict hgt).ne h.symm).elim
  have hMaps : good.MapsTo f (univ : Finset (Fin n)) := by
    intro x _
    exact mem_univ _
  obtain ⟨π,hPi⟩ := hMaps.exists_equiv_extend_of_card_eq (by simp) hInj
  let toAll : (univ : Finset (Fin n)) ≃ Fin n :=
    ⟨Subtype.val,fun x => ⟨x,mem_univ _⟩,fun _ => rfl,fun _ => rfl⟩
  refine ⟨π.trans toAll,fun x hx => ?_,?_⟩
  · change ((π x).val : Fin n).val = _
    rw [hPi x hx,hF x hx]
  · let bad := (univ : Finset (Fin n)).filter (fun x => n ≤ x.val+shift (owner x))
    let mirror (x : bad) : Fin U :=
      ⟨n-1-x.val.val,by
        have hs := hBound (owner x)
        have hx := (mem_filter.mp x.property).2
        have hx' := x.val.isLt
        omega⟩
    have hMirror : Function.Injective mirror := by
      intro x y h
      apply Subtype.ext
      apply Fin.ext
      have hh := congrArg Fin.val h
      change n-1-x.val.val = n-1-y.val.val at hh
      have hx := x.val.isLt
      have hy := y.val.isLt
      omega
    simpa only [Fintype.card_coe,Fintype.card_fin] using Fintype.card_le_of_injective mirror hMirror

end

end HarmoniousTrees.CompactDense
