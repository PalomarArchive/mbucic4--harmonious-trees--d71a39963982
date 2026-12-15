module

public import Mathlib.Data.Finset.Card
public import Mathlib.Data.Fintype.Card
public import Mathlib.Tactic

@[expose] public section

/-! One child of every nonleaf gives the room outside the stars. -/

open Finset

namespace HarmoniousTrees.CompactDense

noncomputable section

variable {V : Type*} [Fintype V] [DecidableEq V]

theorem dense_star_room (parent : V → Option V) (nonleaves high stars : Finset V)
    (child : nonleaves → V) (hChild : ∀ v, parent (child v) = some v.val)
    (hStar : ∀ x ∈ stars, ∃ a ∈ high, parent x = some a) :
    stars.card+nonleaves.card ≤ Fintype.card V+2*high.card := by
  classical
  have hInj : Function.Injective child := by
    intro v w he
    exact Subtype.ext (Option.some.inj ((hChild v).symm.trans ((congrArg parent he).trans (hChild w))))
  let badParent := (univ : Finset nonleaves).filter (fun v => v.val ∈ high)
  let badChild := (univ : Finset nonleaves).filter (fun v => child v ∈ high)
  let good := (univ : Finset nonleaves) \ (badParent ∪ badChild)
  let W := good.image child
  have hParent : badParent.card ≤ high.card := by
    exact card_le_card_of_injOn Subtype.val (fun v hv => (mem_filter.mp hv).2)
      (fun _ _ _ _ h => Subtype.ext h)
  have hBadChild : badChild.card ≤ high.card :=
    card_le_card_of_injOn child (fun v hv => (mem_filter.mp hv).2) hInj.injOn
  have hGood : nonleaves.card ≤ W.card+2*high.card := by
    have h := card_le_card_sdiff_add_card (s := (univ : Finset nonleaves))
      (t := badParent ∪ badChild)
    rw [card_univ,Fintype.card_coe] at h
    have hB := (card_union_le badParent badChild).trans (Nat.add_le_add hParent hBadChild)
    have hW : W.card=good.card := card_image_of_injective _ hInj
    change nonleaves.card ≤ good.card+(badParent ∪ badChild).card at h
    omega
  have hDisj : Disjoint stars W := by
    refine disjoint_left.mpr (fun x hx hx' => ?_)
    obtain ⟨v,hv,rfl⟩ := mem_image.mp hx'
    obtain ⟨a,ha,he⟩ := hStar (child v) hx
    have hEq : v.val=a := Option.some.inj ((hChild v).symm.trans he)
    have hd := (mem_sdiff.mp hv).2
    exact hd (mem_union_left _ (mem_filter.mpr ⟨mem_univ _,hEq.symm ▸ ha⟩))
  have hUnion := card_le_card (subset_univ (stars ∪ W))
  rw [card_union_of_disjoint hDisj,card_univ] at hUnion
  omega

end

end HarmoniousTrees.CompactDense
