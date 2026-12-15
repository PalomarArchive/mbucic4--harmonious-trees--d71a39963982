module

public import HarmoniousTrees.Compact.DensePathParity

@[expose] public section

/-! Pair all uncovered colours, respecting parity when the cyclic order is even. -/

open Finset
open scoped BigOperators Classical

namespace HarmoniousTrees.CompactDense

noncomputable section

variable {G : Type*} [DecidableEq G] {n : ℕ} [NeZero n]

private theorem pairing_even_set (W : Finset G) (hW : W.card%2=0) :
    ∃ k : ℕ, Nonempty ((Fin k × Bool) ≃ W) := by
  let k := W.card/2
  have hCount : k*2=W.card := by dsimp only [k]; omega
  exact ⟨k,⟨Fintype.equivOfCardEq (by simpa only [Fintype.card_prod,Fintype.card_fin,Fintype.card_bool,
    Fintype.card_coe] using hCount)⟩⟩

private theorem odd_color_count_even (W : Finset (ZMod n)) (σ : ZMod n)
    (hEven : n%2=0) (hSize : W.card%2=0)
    (hSum : 2 • σ = (∑ x ∈ W, x)-(W.card : ZMod n)) :
    (W.filter (fun x => x.val%2=1)).card%2=0 := by
  let hom := ZMod.castHom (Nat.dvd_of_mod_eq_zero hEven) (ZMod 2)
  have h := congrArg hom hSum
  have hSizeCast : (W.card : ZMod 2)=0 := by
    rw [← ZMod.val_eq_zero,ZMod.val_natCast]
    exact hSize
  have hTwo (z : ZMod 2) : (2 : ℕ) • z = 0 := by
    rw [nsmul_eq_mul]
    change (2 : ZMod 2)*z=0
    rw [show (2:ZMod 2)=0 by decide,zero_mul]
  simp only [map_nsmul,map_sub,map_sum,map_natCast,hSizeCast,hTwo,sub_zero] at h
  have hAt (x : ZMod n) : hom x = if x.val%2=1 then 1 else 0 := by
    apply (ZMod.val_injective 2)
    rw [ZMod.castHom_apply,ZMod.cast_eq_val,ZMod.val_natCast]
    by_cases hx : x.val%2=1
    · simp [hx]
      decide
    · have h0 : x.val%2=0 := by omega
      simp [hx,h0]
  simp_rw [hAt,← sum_filter,sum_const,nsmul_eq_mul,mul_one] at h
  have hVal := congrArg ZMod.val h.symm
  simpa only [ZMod.val_natCast,ZMod.val_zero] using hVal

theorem exists_parity_color_pairing (W : Finset (ZMod n)) (σ : ZMod n) (hSize : W.card%2=0)
    (hSum : 2 • σ = (∑ x ∈ W, x)-(W.card : ZMod n)) :
    ∃ (I : Type) (_ : Fintype I) (pairs : I × Bool ≃ W),
      ∀ i, n%2=0 → (pairs (i,false)).val.val%2 = (pairs (i,true)).val.val%2 := by
  classical
  by_cases hEven : n%2=0
  · let O := W.filter (fun x => x.val%2=1)
    let E := W.filter (fun x => x.val%2≠1)
    have hOdd : O.card%2=0 := odd_color_count_even W σ hEven hSize hSum
    have hTotal : O.card+E.card=W.card := card_filter_add_card_filter_not (s := W) _
    have hEvenCard : E.card%2=0 := by omega
    obtain ⟨o,⟨odd⟩⟩ := pairing_even_set O hOdd
    obtain ⟨e,⟨even⟩⟩ := pairing_even_set E hEvenCard
    let F : O ⊕ E ≃ W :=
      ⟨Sum.elim (fun x => ⟨x.val,(mem_filter.mp x.property).1⟩) (fun x => ⟨x.val,(mem_filter.mp x.property).1⟩),
        fun x => if hx : x.val.val%2=1 then .inl ⟨x.val,mem_filter.mpr ⟨x.property,hx⟩⟩
          else .inr ⟨x.val,mem_filter.mpr ⟨x.property,hx⟩⟩,
        by rintro (x | x) <;> simp only [Sum.elim_inl,Sum.elim_inr] <;>
          first | simp [(mem_filter.mp x.property).2] | rfl,
        fun x => by by_cases hx : x.val.val%2=1 <;> simp [hx]⟩
    let I := Fin o ⊕ Fin e
    let pairs : I × Bool ≃ W :=
      (Equiv.sumProdDistrib (Fin o) (Fin e) Bool).trans ((Equiv.sumCongr odd even).trans F)
    refine ⟨I,inferInstance,pairs,fun i _ => ?_⟩
    cases i with
    | inl i =>
      change (odd (i,false)).val.val%2=(odd (i,true)).val.val%2
      exact ((mem_filter.mp (odd (i,false)).property).2).trans ((mem_filter.mp (odd (i,true)).property).2).symm
    | inr i =>
      change (even (i,false)).val.val%2=(even (i,true)).val.val%2
      have h0 := (mem_filter.mp (even (i,false)).property).2
      have h1 := (mem_filter.mp (even (i,true)).property).2
      omega
  · obtain ⟨k,⟨pairs⟩⟩ := pairing_even_set W hSize
    exact ⟨Fin k,inferInstance,pairs,fun _ hn => (hEven hn).elim⟩

end

end HarmoniousTrees.CompactDense
