module

public import HarmoniousTrees.Compact.ExactLibraryPartition
public import HarmoniousTrees.Compact.ExactRowCharges

@[expose] public section

/-! The integer-coordinate and cyclic charges sum to zero along every token. -/

open Finset
open scoped BigOperators Classical

namespace HarmoniousTrees.CompactDense

open CubeTransfers DenseExact HallPaige DigitTrades

noncomputable section

variable {d b n : ℕ} [NeZero n] {W U : Type*} [AddCommGroup W]

def signedCharge (positive : Bool) (x : W) : W := if positive then x else -x

def ExactSymbol.expandedCharge (a : Cube d → ZMod n) (w : Cube d → Fin 2 → ℤ) :
    ExactSymbol d → ExpandedCharge n (Fin 2)
  | .input x => (a x,w x)
  | .digit j _ => digitSymbol j
  | .coordinate k _ => integerSymbol k

private theorem signedTerms_charge (terms : List (U × ℤ)) (value : U → W) :
    ((signedTerms terms).map (fun x => signedCharge x.2 (value x.1))).sum =
      (terms.map (fun x => x.2 • value x.1)).sum := by
  induction terms with
  | nil => rfl
  | cons head tail ih =>
    obtain ⟨a,c⟩ := head
    simp only [signedTerms,List.flatMap_cons,List.map_append,List.sum_append,List.map_cons,List.sum_cons,
      List.map_replicate,List.sum_replicate]
    rw [show ((tail.flatMap (fun item => List.replicate item.2.natAbs (item.1,decide (0 ≤ item.2)))).map
      (fun x => signedCharge x.2 (value x.1))).sum = _ from ih,← natCast_zsmul]
    by_cases hc : 0 ≤ c
    · simp [signedCharge,hc,Int.natAbs_of_nonneg hc]
    · have hf : (c.natAbs : ℤ) = -c := by rw [← Int.natAbs_neg,Int.natAbs_of_nonneg (by omega : 0 ≤ -c)]
      simp [signedCharge,hc,hf]

private theorem exactRowTerms_charge (a : Cube d → ZMod n) (w : Cube d → Fin 2 → ℤ)
    (value : ExactSymbol d → W) (row : ExactRelationRow d b (Fin 2)) :
    ((exactRowTerms a w row).map (fun u => u.2 • value u.1)).sum =
      exactRowSum a w (fun x => value (.input x)) (fun j x => value (.digit j x))
        (fun k x => value (.coordinate k x)) row := by
  rcases row with x | x | ⟨j,x⟩ | ⟨k,e⟩ | ⟨j,e⟩
  · simp only [exactRowTerms,exactRowSum,List.map_append,List.sum_append,List.map_cons,List.map_nil,
      List.sum_cons,List.sum_nil,List.map_ofFn,List.sum_ofFn,
      Function.comp_apply,one_zsmul,neg_zsmul,add_zero,sum_neg_distrib,sub_eq_add_neg]
  · simp [exactRowTerms,exactRowSum,List.map_ofFn,List.sum_ofFn]
  · simp [exactRowTerms,exactRowSum,sub_eq_add_neg,two_zsmul,two_nsmul]
  · simp [exactRowTerms,exactRowSum,sub_eq_add_neg]
  · simp [exactRowTerms,exactRowSum,sub_eq_add_neg]

private theorem signedCharge_reverse_sum (terms : List (U × Bool)) (value : U → W) :
    (terms.map (fun u => signedCharge (!u.2) (value u.1))).sum =
      -(terms.map (fun u => signedCharge u.2 (value u.1))).sum := by
  induction terms with
  | nil => simp
  | cons u tail ih =>
    obtain ⟨x,s⟩ := u
    cases s <;> simp only [List.map_cons,List.sum_cons,ih] <;> simp [signedCharge,add_comm]

theorem exact_token_generic_charge (a : Cube d → ZMod n) (w : Cube d → Fin 2 → ℤ)
    (value : ExactSymbol d → W) (t : ExactRowToken d b) :
    ((exactTokenTerms a w t).map (fun u => signedCharge u.2 (value u.1))).sum =
      signedCharge t.2.2 (exactRowSum a w (fun x => value (.input x)) (fun j x => value (.digit j x))
        (fun k x => value (.coordinate k x)) t.1) := by
  have hRow := (signedTerms_charge (exactRowTerms a w t.1) value).trans (exactRowTerms_charge a w value t.1)
  by_cases h : t.2.2 = true
  · simpa only [exactTokenTerms,List.map_map,Function.comp_def,h,ite_true,signedCharge,Prod.eta] using hRow
  · have hFalse := Bool.eq_false_of_not_eq_true h
    simp only [exactTokenTerms,List.map_map,Function.comp_def,hFalse,Bool.false_eq_true,ite_false]
    rw [signedCharge_reverse_sum,hRow,signedCharge]
    simp [hFalse]

theorem exact_token_expanded_charge_zero (a : Cube d → ZMod n) (w : Cube d → Fin 2 → ℤ)
    (hb : n < 2^b) (t : ExactRowToken d b) :
    ((exactTokenTerms a w t).map (fun u => signedCharge u.2 (ExactSymbol.expandedCharge a w u.1))).sum = 0 := by
  rw [exact_token_generic_charge]
  change signedCharge t.2.2
    (exactRowSum a w (fun x => (a x,w x)) (fun j _ => digitSymbol j) (fun k _ => integerSymbol k) t.1) = 0
  rw [exact_row_charge_zero a w hb t.1]
  simp [signedCharge]

def expandedToCharge : ExpandedCharge n (Fin 2) →+ Charge (ZMod n) where
  toFun x := (x.1,x.2 0,x.2 1)
  map_zero' := rfl
  map_add' _ _ := rfl

def ReserveRelationLibrary.symbolCharge {R : Triple (ZMod n)} (L : ReserveRelationLibrary R)
    (s : ExactSymbol L.d) : Charge (ZMod n) :=
  expandedToCharge (s.expandedCharge L.label L.coordinate)

theorem ReserveRelationLibrary.inputSymbol_charge {R : Triple (ZMod n)} (L : ReserveRelationLibrary R)
    (v : taggedVertices R) : L.symbolCharge (.input (L.place v)) = vertexCharge v.val := by
  simp only [ReserveRelationLibrary.symbolCharge,ExactSymbol.expandedCharge,expandedToCharge,
    AddMonoidHom.coe_mk,ZeroHom.coe_mk,ReserveRelationLibrary.coordinate,ReserveRelationLibrary.label,
    Matrix.cons_val_zero,Matrix.cons_val_one,Matrix.cons_val_fin_one,Prod.mk.eta,L.input_value]

theorem ReserveRelationLibrary.token_charge_zero {R : Triple (ZMod n)} (L : ReserveRelationLibrary R)
    (hb : n < 2^b) (t : ExactRowToken L.d b) :
    ((exactTokenTerms L.label L.coordinate t).map (fun u => signedCharge u.2 (L.symbolCharge u.1))).sum = 0 := by
  have h := congrArg expandedToCharge (exact_token_expanded_charge_zero L.label L.coordinate hb t)
  simp only [map_list_sum,List.map_map,Function.comp_def,map_zero] at h
  have hMap (u : ExactSymbol L.d × Bool) : expandedToCharge
      (signedCharge u.2 (ExactSymbol.expandedCharge L.label L.coordinate u.1)) =
      signedCharge u.2 (L.symbolCharge u.1) := by
    obtain ⟨x,c⟩ := u
    cases c <;> simp [signedCharge,ReserveRelationLibrary.symbolCharge]
  simpa only [hMap] using h

end

end HarmoniousTrees.CompactDense
