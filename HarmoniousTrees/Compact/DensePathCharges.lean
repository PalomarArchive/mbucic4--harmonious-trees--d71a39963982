module

public import HarmoniousTrees.Compact.DensePathElimination
public import HarmoniousTrees.Compact.DenseColorPairing

@[expose] public section

/-! Choose the phase for each bad colour pair so that all charges balance exactly. -/

open Finset
open scoped BigOperators Classical

namespace HarmoniousTrees.CompactDense

noncomputable section

variable {n : ℕ} [NeZero n]

theorem exists_balanced_dense_path_charges (hn : 20<n) (W : Finset (ZMod n)) (hW : W.Nonempty)
    (hEven : W.card%2=0) (σ : ZMod n) (hSum : 2 • σ = (∑ w ∈ W,w)-(W.card : ZMod n)) :
    ∃ (I : Type) (_ : Fintype I) (pair : I × Bool ≃ W) (charge : I → PathCharge n),
      (∀ i, (charge i).first=(pair (i,false)).val ∧ (charge i).last=(pair (i,true)).val) ∧
      (∑ i, (charge i).amount)=σ := by
  obtain ⟨I,hI,pair,hParity⟩ := exists_parity_color_pairing W σ hEven hSum
  letI := hI
  let gap (i : I) : Prop := (pair (i,true)).val-(pair (i,false)).val ∉ ({2,6,10} : Finset (ZMod n))
  let flip (i : I) : Bool ≃ Bool := if gap i then Equiv.refl _ else Equiv.swap false true
  let order : I × Bool ≃ I × Bool :=
    ⟨fun x => (x.1,flip x.1 x.2),fun x => (x.1,(flip x.1).symm x.2),
      fun x => Prod.ext rfl ((flip x.1).symm_apply_apply x.2),
      fun x => Prod.ext rfl ((flip x.1).apply_symm_apply x.2)⟩
  let P := order.trans pair
  let γ (i : I) := (P (i,false)).val
  let η (i : I) := (P (i,true)).val
  have hGap (i : I) : η i-γ i ∉ ({2,6,10} : Finset (ZMod n)) := by
    by_cases h : gap i
    · simp only [η,γ,P,Equiv.trans_apply,order,Equiv.coe_fn_mk,flip,ite_eq_left h,Equiv.refl_apply]
      exact h
    · have hr := (order_exceptional_pair hn (pair (i,false)).val (pair (i,true)).val).resolve_left h
      simpa [η,γ,P,order,flip,h] using hr
  have hPar (i : I) (h : n%2=0) : (γ i).val%2=(η i).val%2 := by
    by_cases h' : gap i
    · simpa [η,γ,P,order,flip,h'] using hParity i h
    · simpa [η,γ,P,order,flip,h'] using (hParity i h).symm
  let e (i : I) := (exceptional_path_phase_exists (γ i) (η i) (hPar i)).choose
  have he (i : I) : 2 • e i=η i-γ i-6 := (exceptional_path_phase_exists (γ i) (η i) (hPar i)).choose_spec
  let cost (i : I) := γ i+e i+2
  have hCost (i : I) : 2 • cost i=γ i+η i-2 := by
    have h := he i
    rw [two_nsmul] at h ⊢
    dsimp only [cost]
    linear_combination h
  have hSize : W.card=2*Fintype.card I := by
    have h := Fintype.card_congr P
    simp only [Fintype.card_prod,Fintype.card_coe,Fintype.card_bool] at h
    omega
  have hWsum : (∑ i, (γ i+η i))=∑ x ∈ W,x := by
    calc
      _ = ∑ q : I × Bool, (P q).val := by
        rw [Fintype.sum_prod_type]
        apply sum_congr rfl
        intro i _
        rw [Fintype.sum_bool, add_comm]
      _ = ∑ q : W, q.val := Fintype.sum_equiv P _ _ (fun _ => rfl)
      _ = _ := sum_attach W id
  have hDouble : 2 • (∑ i, cost i)=2 • σ := by
    rw [Finset.smul_sum]
    simp_rw [hCost]
    rw [sum_sub_distrib,hWsum,sum_const,card_univ,hSum,hSize]
    simp only [Nat.cast_mul,Nat.cast_ofNat,nsmul_eq_mul]
    ring
  let diff := σ-(∑ i, cost i)
  have hDiff : 2 • diff=0 := by unfold diff; rw [nsmul_sub,hDouble,sub_self]
  obtain ⟨w,hw⟩ := hW
  let j := (P.symm ⟨w,hw⟩).1
  let e' (i : I) := e i+if i=j then diff else 0
  have he' (i : I) : 2 • e' i=η i-γ i-6 := by
    unfold e'
    rw [nsmul_add,he]
    by_cases h : i=j <;> simp [h,hDiff]
  let charge (i : I) : PathCharge n :=
    ⟨γ i,η i,e' i,he' i,(exceptional_phase_separates _ _ _ (hGap i) (he' i)).1,
      (exceptional_phase_separates _ _ _ (hGap i) (he' i)).2.1,
      (exceptional_phase_separates _ _ _ (hGap i) (he' i)).2.2⟩
  refine ⟨I,hI,P,charge,fun _ => ⟨rfl,rfl⟩,?_⟩
  have hAmount (i : I) : (charge i).amount=cost i+(if i=j then diff else 0) := by
    dsimp only [charge,PathCharge.amount,cost,e']
    abel
  simp_rw [hAmount,sum_add_distrib,sum_ite_eq',mem_univ,ite_true,diff]
  abel

end

end HarmoniousTrees.CompactDense
