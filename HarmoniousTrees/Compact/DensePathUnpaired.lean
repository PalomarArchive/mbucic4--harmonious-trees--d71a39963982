module

public import HarmoniousTrees.Compact.DensePathColourPairs
public import HarmoniousTrees.Compact.DensePathBalance

@[expose] public section

/-! Leave a nonempty even set of exceptional colours, so a phase can absorb
the possible element of order two in the residual sum. -/

open Finset
open scoped Classical symmDiff BigOperators

namespace HarmoniousTrees.CompactDense

noncomputable section

variable {A : Type*} [AddCommGroup A] [DecidableEq A]

theorem retain_pairs_with_remainder (S colours : Finset A) (step : A) (hc : colours.Nonempty)
    (hInj : Set.InjOn (fun x : A × Bool => x.1+(if x.2 then step else 0))
      (↑(S ×ˢ (univ : Finset Bool) : Finset (A × Bool)) : Set (A × Bool))) :
    ∃ R W : Finset A, R ⊆ S ∧ pathColourPairSet R step ⊆ colours ∧ W.Nonempty ∧
      W = colours \ pathColourPairSet R step ∧
      (S \ R).card ≤ (pathColourPairSet S step \ colours).card + 1 ∧
      W.card ≤ 2*(pathColourPairSet S step ∆ colours).card + 2 ∧
      2*R.card+W.card=colours.card ∧
      (∑ z ∈ colours,z)=2 • (∑ x ∈ R,x)+R.card • step+∑ w ∈ W,w := by
  let U := availablePathStarts S colours step
  let W := colours \ pathColourPairSet U step
  obtain ⟨hUS,hAvail,hMiss,hW,hCount,hSum⟩ := retain_available_path_pairs S colours step hInj
  change U ⊆ S at hUS
  change pathColourPairSet U step ⊆ colours at hAvail
  change (S \ U).card ≤ _ at hMiss
  change W.card ≤ _ at hW
  change 2 * U.card + W.card = colours.card at hCount
  rcases W.eq_empty_or_nonempty with hEmpty | hSome
  · rw [hEmpty,card_empty] at hCount
    have hPos := card_pos.mpr hc
    obtain ⟨x,hx⟩ := card_pos.mp (by omega : 0 < U.card)
    let R := U.erase x
    let V := colours \ pathColourPairSet R step
    have hRU : R ⊆ U := erase_subset _ _
    have hRS := hRU.trans hUS
    have hSub : R ×ˢ (univ : Finset Bool) ⊆ S ×ˢ univ :=
      product_subset_product hRS (Subset.refl _)
    have hRC : pathColourPairSet R step ⊆ colours :=
      (Finset.image_mono (fun x : A × Bool => x.1 + (if x.2 then step else 0))
        (product_subset_product hRU (Subset.refl (univ : Finset Bool)))).trans hAvail
    obtain ⟨hSize,hValue⟩ := path_colour_pair_set_card R step (hInj.mono hSub)
    have hR : R.card + 1 = U.card := card_erase_add_one hx
    have hV : V.card + (pathColourPairSet R step).card = colours.card := card_sdiff_add_card_eq_card hRC
    have hSR := card_sdiff_add_card_eq_card hRS
    have hSU := card_sdiff_add_card_eq_card hUS
    refine ⟨R,V,hRS,hRC,card_pos.mp (by omega),rfl,by omega,by omega,by omega,?_⟩
    have hp := sum_sdiff (f := fun a : A => a) hRC
    change (∑ w ∈ V,w) + (∑ y ∈ pathColourPairSet R step,y) = (∑ y ∈ colours,y) at hp
    rw [← hp,hValue,add_comm]
  · exact ⟨U,W,hUS,hAvail,hSome,rfl,by omega,by omega,hCount,hSum⟩

theorem path_unpaired_charge_sum {n : ℕ} [NeZero n] (K L Z W colours : Finset (ZMod n))
    (hC : colours.card = 6 * K.card)
    (hParts : 2 * Z.card + W.card = colours.card)
    (hSum : (∑ z ∈ colours,z) = 2 • (∑ x ∈ Z,x) + Z.card • (2 : ZMod n) + ∑ w ∈ W,w)
    (hLabels : (∑ z ∈ colours,z) = 2 • ((∑ x ∈ K,x)+(∑ y ∈ L,y)) + (3*K.card) • (2 : ZMod n)) :
    W.card % 2 = 0 ∧ 2 • pathResidualSum K L Z = (∑ w ∈ W,w) - (W.card : ZMod n) := by
  have he : Even W.card := ⟨W.card/2,by omega⟩
  have hh := double_path_residual_sum K L Z W colours 2 hSum hLabels (hParts.trans hC) he
  have hc : (W.card / 2) • (2 : ZMod n) = (W.card : ZMod n) := by
    rw [nsmul_eq_mul]
    simpa only [Nat.cast_mul,Nat.cast_ofNat] using
      congrArg (fun t : ℕ => (t : ZMod n)) (show W.card/2*2=W.card by omega)
  rw [hc] at hh
  exact ⟨by omega,hh⟩

end

end HarmoniousTrees.CompactDense
