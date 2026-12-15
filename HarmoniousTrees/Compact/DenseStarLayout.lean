module

public import HarmoniousTrees.Compact.StarSchedule
public import HarmoniousTrees.Compact.DenseStarAllocation
public import HarmoniousTrees.Compact.DenseSmallCore
public import HarmoniousTrees.Compact.StarCertificate

@[expose] public section

/-! Lift the ordered quota schedule to the cyclic group, including the zero-demand case. -/

open Finset
open scoped BigOperators Classical ZMod

namespace HarmoniousTrees.CompactDense

noncomputable section

variable {n : ℕ} [NeZero n] {I : Type*} [Fintype I] [DecidableEq I]

structure StarLayout (d : I → ℕ) (shift : I → ZMod n) (U : ℕ) where
  owner : ZMod n → I
  π : ZMod n ≃ ZMod n
  bad : Finset (ZMod n)
  small : bad.card ≤ U
  move : ∀ x ∉ bad, π x = x + shift (owner x)
  quota : ∀ i, |((positionsFor univ owner i).card : ℝ) * ((∑ j, d j : ℕ) / (n:ℝ)) - d i| ≤ 1

private theorem round_estimate {a l t n : ℕ} (hn : 0 < n) (hl : l ≤ n)
    (h : |((a*l:ℕ):ℤ)-(n:ℤ)*t| < (l:ℤ)) :
    |(a:ℝ)*((l:ℝ)/n) - t| ≤ 1 := by
  have h' : |(a:ℝ)*l-(n:ℝ)*t| < (l:ℝ) := by exact_mod_cast h
  have hn' : 0 < (n:ℝ) := by exact_mod_cast hn
  rw [← mul_div_assoc,div_sub' (by positivity : (n:ℝ) ≠ 0),abs_div,abs_of_pos hn',div_le_one hn']
  exact h'.le.trans (by exact_mod_cast hl)

set_option maxHeartbeats 800000 in
theorem exists_star_layout (i₀ : I) (d : I → ℕ) (shift : I → ZMod n) (U : ℕ)
    (hd : (∑ i, d i) ≤ n) (hU : ∀ i, (shift i).val ≤ U) :
    Nonempty (StarLayout d shift U) := by
  classical
  by_cases h : (∑ i, d i) = 0
  · refine ⟨⟨fun _ => i₀,Equiv.addRight (shift i₀),∅,by simp,fun _ _ => rfl,?_⟩⟩
    intro i
    have hz : d i ≤ ∑ j, d j := single_le_sum (f := d) (fun _ _ => Nat.zero_le _) (mem_univ _)
    have hi : d i = 0 := by omega
    simp [h,hi]
  let k := Fintype.card I
  let val (i) := (shift i).val
  let e : Fin k ≃ I := RootedOrientation.increasingEnumeration val
  let z : Fin n ≃ ZMod n := ⟨fun i => i.val,fun x => ⟨x.val,x.val_lt⟩,
    fun i => Fin.ext (ZMod.val_natCast_of_lt i.isLt),fun x => ZMod.natCast_zmod_val x⟩
  have hs : (∑ i, d (e i)) = ∑ i, d i := Equiv.sum_comp e d
  obtain ⟨f,π,hRound,hMove,hBad⟩ := exists_star_quota_schedule n (fun i => d (e i))
    (hs.symm ▸ Nat.pos_of_ne_zero h) (val ∘ e) (RootedOrientation.increasingEnumeration_monotone val)
    U (fun i => hU _)
  let g (x : ZMod n) := e (f (z.symm x))
  let bad := univ.filter fun x : Fin n => n ≤ x.val + val (e (f x))
  refine ⟨⟨g,(z.symm.trans π).trans z,bad.map z.toEmbedding,(card_map _).trans_le hBad,?_,?_⟩⟩
  · intro x hx
    obtain ⟨u,rfl⟩ := z.surjective x
    have hu : u.val+val (e (f u)) < n := by
      by_contra! he
      exact hx (mem_map.mpr ⟨u,mem_filter.mpr ⟨mem_univ _,he⟩,rfl⟩)
    change z (π (z.symm (z u))) = z u + shift (e (f (z.symm (z u))))
    rw [z.symm_apply_apply]
    change ((π u).val : ZMod n) = (u.val:ZMod n) + shift (e (f u))
    rw [hMove _ hu,Nat.cast_add,Function.comp_apply]
    exact congrArg (fun x : ZMod n => (u.val:ZMod n)+x) (ZMod.natCast_zmod_val _)
  · intro i
    obtain ⟨j,rfl⟩ := e.surjective i
    have he : positionsFor univ g (e j) = (univ.filter fun x => f x = j).map z.toEmbedding := by
      ext x
      obtain ⟨u,rfl⟩ := z.surjective x
      simp [positionsFor,g,mem_map]
    rw [he,card_map]
    apply round_estimate (NeZero.pos n) hd
    simpa only [hs] using hRound j

end

end HarmoniousTrees.CompactDense
