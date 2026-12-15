module

public import Mathlib.Data.ZMod.Basic
public import Mathlib.Tactic

@[expose] public section

/-! A finite catalogue covers every list of at most ten signed affine requests. -/

open Finset
open scoped BigOperators

namespace HarmoniousTrees.CompactDense

noncomputable section

variable {n : ℕ} [NeZero n]

abbrev SignedRequest (n : ℕ) := Bool × ZMod n × Fin 3

abbrev SignedMenu (n : ℕ) := Fin 10 → Option (SignedRequest n)

def signedMenuActive (M : SignedMenu n) : Finset (Fin 10) :=
  univ.filter (fun j => (M j).isSome)

def signedMenuData (M : SignedMenu n) (j : Fin 10) : SignedRequest n :=
  (M j).getD (true,0,0)

def signedMenuSlope (M : SignedMenu n) (j : Fin 10) : ℤ :=
  if (signedMenuData M j).1 then 1 else -1

theorem signedMenuSlope_natAbs (M : SignedMenu n) (j : Fin 10) :
    (signedMenuSlope M j).natAbs = 1 := by
  unfold signedMenuSlope
  split <;> decide

theorem card_signedMenu (n : ℕ) [NeZero n] : Fintype.card (SignedMenu n) = (1+6*n)^10 := by
  simp only [SignedMenu,SignedRequest,Fintype.card_fun,Fintype.card_option,Fintype.card_prod,
    Fintype.card_bool,Fintype.card_fin,ZMod.card]
  ring

theorem signed_menu_represents {J : Type*} [DecidableEq J] (requests : Finset J)
    (hSmall : requests.card ≤ 10) (slope : J → ℤ) (c : J → ZMod n) (part : J → Fin 3)
    (hSlope : ∀ j ∈ requests, slope j = 1 ∨ slope j = -1) :
    ∃ (M : SignedMenu n) (e : requests ≃ signedMenuActive M), ∀ j : requests,
      signedMenuSlope M (e j) = slope j.val ∧ (signedMenuData M (e j)).2.1 = c j.val ∧
        (signedMenuData M (e j)).2.2 = part j.val := by
  classical
  have hCard : Fintype.card requests ≤ Fintype.card (Fin 10) := by
    simpa only [Fintype.card_coe,Fintype.card_fin] using hSmall
  obtain ⟨place⟩ : Nonempty (requests ↪ Fin 10) := Function.Embedding.nonempty_of_card_le hCard
  let pick (j : requests) : SignedRequest n := (decide (slope j.val = 1),c j.val,part j.val)
  let M (i : Fin 10) := if hi : i ∈ Set.range place then some (pick hi.choose) else none
  have hAt (j : requests) : M (place j) = some (pick j) := by
    have hj : place j ∈ Set.range place := ⟨j,rfl⟩
    simp only [M,dite_eq_left hj]
    rw [place.injective hj.choose_spec]
  have hRange (i : Fin 10) : i ∈ signedMenuActive M ↔ i ∈ Set.range place := by
    simp only [signedMenuActive,mem_filter,mem_univ,true_and]
    by_cases hi : i ∈ Set.range place
    · simp only [M,dite_eq_left hi,Option.isSome_some,hi]
    · simp only [M,dite_eq_right hi,Option.isSome_none,hi,Bool.false_eq_true]
  let e : requests ≃ signedMenuActive M :=
    ⟨fun j => ⟨place j,(hRange (place j)).mpr ⟨j,rfl⟩⟩,
      fun i => ((hRange i.val).mp i.property).choose,
      fun j => place.injective (((hRange (place j)).mp ((hRange (place j)).mpr ⟨j,rfl⟩)).choose_spec),
      fun i => Subtype.ext (((hRange i.val).mp i.property).choose_spec)⟩
  refine ⟨M,e,fun j => ?_⟩
  change signedMenuSlope M (place j) = slope j.val ∧
    (signedMenuData M (place j)).2.1 = c j.val ∧ (signedMenuData M (place j)).2.2 = part j.val
  rcases hSlope j.val j.property with h | h
  · simp [signedMenuSlope,signedMenuData,hAt,pick,h]
  · simp [signedMenuSlope,signedMenuData,hAt,pick,h]

end

end HarmoniousTrees.CompactDense
