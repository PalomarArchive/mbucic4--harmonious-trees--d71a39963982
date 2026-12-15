module

public import HarmoniousTrees.Compact.ExactDigits
public import HarmoniousTrees.Compact.SignedSublist
public import HarmoniousTrees.ReserveMarking

@[expose] public section

/-! The reserve relation library and its signed rows. -/

open Finset
open scoped BigOperators

namespace HarmoniousTrees.CompactDense

open CubeTransfers DigitTrades

noncomputable section

abbrev CubeEdge (d : ℕ) := {p : Cube d × Cube d // Adj d p.1 p.2}

noncomputable instance {d : ℕ} : Fintype (CubeEdge d) := Fintype.ofFinite _

abbrev ExactRelationRow (d b : ℕ) (K : Type*) :=
  Cube d ⊕ Cube d ⊕ (Fin b × Cube d) ⊕ (K × CubeEdge d) ⊕ (Fin b × CubeEdge d)

def exactRowCapacity {d b : ℕ} {K : Type*} : ExactRelationRow d b K → ℕ
  | .inl _ => 1
  | .inr (.inl _) => 1
  | .inr (.inr (.inl _)) => 2
  | .inr (.inr (.inr (.inl _))) => 1
  | .inr (.inr (.inr (.inr _))) => 8

variable {d b n : ℕ} {K : Type*} [Fintype K]

theorem card_cubeEdge (d : ℕ) : Fintype.card (CubeEdge d) = 2^d*d := by
  let e : CubeEdge d ≃ (Σ x : Cube d, neighbours d x) :=
    ⟨fun p => ⟨p.val.1,⟨p.val.2,(mem_neighbours d p.val.1 p.val.2).mpr p.property⟩⟩,
      fun p => ⟨(p.1,p.2.val),(mem_neighbours d p.1 p.2.val).mp p.2.property⟩,
      fun _ => rfl,fun _ => rfl⟩
  rw [Fintype.card_congr e,Fintype.card_sigma]
  simp [ReserveMarking.card_cube,nsmul_eq_mul]

theorem card_exactRelationRow (d b : ℕ) (K : Type*) [Fintype K] :
    Fintype.card (ExactRelationRow d b K) = 2^d*(2+b+d*(Fintype.card K+b)) := by
  simp only [ExactRelationRow,Fintype.card_sum,Fintype.card_prod,Fintype.card_fin,
    ReserveMarking.card_cube,card_cubeEdge]
  ring

def exactRowValue (a : Cube d → ZMod n) (w : Cube d → K → ℤ) (input : Cube d → ℤ)
    (digits : ℕ → Cube d → ℤ) (coords : K → Cube d → ℤ) : ExactRelationRow d b K → ℤ
  | .inl x => input x - (∑ j : Fin b, (digit 2 (a x).val j.val : ℤ)*digits j x) - ∑ k, w x k*coords k x
  | .inr (.inl x) => ∑ j : Fin b, (digit 2 n j.val : ℤ)*digits j x
  | .inr (.inr (.inl (j,x))) => 2*digits j x-digits (j.val+1) x
  | .inr (.inr (.inr (.inl (k,e)))) => coords k e.val.2-coords k e.val.1
  | .inr (.inr (.inr (.inr (j,e)))) => digits j e.val.2-digits j e.val.1

def exactRowCoefficient (r f : Cube d → ℤ) (t : ℕ → Cube d → ℤ)
    (digitEx : ℕ → Cube d → Cube d → ℤ) (coordEx : K → Cube d → Cube d → ℤ) :
    ExactRelationRow d b K → ℤ
  | .inl x => r x
  | .inr (.inl x) => f x
  | .inr (.inr (.inl (j,x))) => t (j.val+1) x
  | .inr (.inr (.inr (.inl (k,e)))) => coordEx k e.val.1 e.val.2
  | .inr (.inr (.inr (.inr (j,e)))) => digitEx j e.val.1 e.val.2

theorem sum_cubeEdge (a : Cube d → Cube d → ℤ) (r : Cube d → ℤ)
    (h : ∀ x y, ¬ Adj d x y → a x y = 0) :
    (∑ e : CubeEdge d, a e.val.1 e.val.2 * (r e.val.1-r e.val.2)) =
      ∑ x, ∑ y, a x y * (r x-r y) := by
  classical
  let S := (univ : Finset (Cube d × Cube d)).filter (fun p => Adj d p.1 p.2)
  let eq : CubeEdge d ≃ S :=
    ⟨fun p => ⟨p.val,mem_filter.mpr ⟨mem_univ _,p.property⟩⟩,
      fun p => ⟨p.val,(mem_filter.mp p.property).2⟩,fun _ => rfl,fun _ => rfl⟩
  let f (p : Cube d × Cube d) := a p.1 p.2 * (r p.1-r p.2)
  calc
    _ = ∑ e : S, f (e : Cube d × Cube d) := Fintype.sum_equiv eq _ _ (fun _ => rfl)
    _ = ∑ p ∈ S, f p := by rw [← attach_eq_univ,sum_attach]
    _ = ∑ p : Cube d × Cube d, f p := sum_subset (subset_univ _) (fun p _ hp => by
      have hp' : ¬ Adj d p.1 p.2 := fun ha => hp (mem_filter.mpr ⟨mem_univ _,ha⟩)
      simp [f,h _ _ hp'])
    _ = _ := by rw [Fintype.sum_prod_type]

theorem sum_cubeEdge_reverse (a : Cube d → Cube d → ℤ) (r : Cube d → ℤ)
    (h : ∀ x y, ¬ Adj d x y → a x y = 0) :
    (∑ e : CubeEdge d, a e.val.1 e.val.2 * (r e.val.2-r e.val.1)) =
      -(∑ x, ∑ y, a x y * (r x-r y)) := by
  calc
    _ = ∑ e : CubeEdge d, -(a e.val.1 e.val.2 * (r e.val.1-r e.val.2)) :=
      sum_congr rfl (fun e _ => by ring)
    _ = _ := by rw [sum_neg_distrib,sum_cubeEdge a r h]

theorem exact_relation_table_for_selection [NeZero n] (hb : n < 2^b)
    (a : Cube d → ZMod n) (w : Cube d → K → ℤ) (r : Cube d → ℤ)
    (hr : ∀ x, r x = 0 ∨ r x = 1) (hw : ∀ x k, |w x k| ≤ 1)
    (hCyclic : ∑ x, (r x : ZMod n)*a x = 0) (hInt : ∀ k, ∑ x, r x*w x k = 0) :
    ∃ chosen : Finset (Σ row : ExactRelationRow d b K, Fin (exactRowCapacity row) × Bool),
      (∀ token ∈ chosen, ∀ x, token.1 = Sum.inl x → r x = 1 ∧ token.2.2 = true) ∧
      (∀ x, r x = 1 → ∃ token ∈ chosen, token.1 = Sum.inl x) ∧
      ∀ input digits coords,
        (∑ token ∈ chosen, signedValue token.2.2 (exactRowValue a w input digits coords token.1)) =
          ∑ x, r x*input x := by
  classical
  have hrAbs (x : Cube d) : |r x| ≤ 1 := by rcases hr x with h | h <;> simp [h]
  obtain ⟨f,t,D,P,hF,hT,hEnd,hD,hP,hFormal⟩ :=
    compact_exact_relation_selection hb a w r hrAbs hw hCyclic hInt
  let c := exactRowCoefficient (b := b) r f t D P
  have hCap (row : ExactRelationRow d b K) : (c row).natAbs ≤ exactRowCapacity row := by
    have hAbs : |c row| ≤ (exactRowCapacity row : ℤ) := by
      rcases row with x | x | ⟨j,x⟩ | ⟨k,e⟩ | ⟨j,e⟩
      · exact hrAbs x
      · exact hF x
      · exact hT _ x
      · have hp := (hP k).1 e.val.1 e.val.2
        simpa only [c,exactRowCoefficient,exactRowCapacity,Nat.cast_one,abs_of_nonneg hp.1] using hp.2
      · have hd := (hD j j.isLt).1 e.val.1 e.val.2
        simpa only [c,exactRowCoefficient,exactRowCapacity,Nat.cast_ofNat,abs_of_nonneg hd.1] using hd.2
    exact_mod_cast (show ((c row).natAbs : ℤ) ≤ exactRowCapacity row by simpa using hAbs)
  obtain ⟨chosen,hSign,hCount,hEvaluation⟩ := bounded_coefficients_have_signed_sublist exactRowCapacity c hCap
  refine ⟨chosen,?_ ,?_,?_⟩
  · intro token ht x he
    have hCard : 0 < (chosen.filter (fun tok => tok.1 = Sum.inl x)).card :=
      card_pos.mpr ⟨token,mem_filter.mpr ⟨ht,he⟩⟩
    have hC : c (Sum.inl x) = r x := rfl
    rw [hCount,hC] at hCard
    have hR : r x = 1 := (hr x).resolve_left (by intro hh; simp [hh] at hCard)
    refine ⟨hR,?_⟩
    exact (hSign token ht).trans (by rw [he,hC,hR]; decide)
  · intro x hx
    have hCard : 0 < (chosen.filter (fun tok => tok.1 = Sum.inl x)).card := by
      rw [hCount,show c (Sum.inl x) = r x from rfl,hx]
      decide
    obtain ⟨token,ht⟩ := card_pos.mp hCard
    exact ⟨token,(mem_filter.mp ht).1,(mem_filter.mp ht).2⟩
  · intro input digits coords
    rw [hEvaluation]
    have hD₀ (j : Fin b) (x y : Cube d) (h : ¬ Adj d x y) : D j x y = 0 :=
      (hD j j.isLt).2.1 x y h
    have hP₀ (k : K) (x y : Cube d) (h : ¬ Adj d x y) : P k x y = 0 :=
      (hP k).2.1 x y h
    have hRows := hFormal input digits coords
    have hLoc : (∑ x, localRelationSum (b := b) a w r f t input digits coords x) =
        (∑ x, r x*(input x-(∑ j : Fin b, (digit 2 (a x).val j.val : ℤ)*digits j x)-∑ k, w x k*coords k x)) +
        (∑ x, f x*(∑ j : Fin b, (digit 2 n j.val : ℤ)*digits j x)) +
        ∑ j : Fin b, ∑ x, t (j.val+1) x*(2*digits j x-digits (j.val+1) x) := by
      simp only [localRelationSum,sum_add_distrib,← Fin.sum_univ_eq_sum_range]
      rw [sum_comm (s := (univ : Finset (Cube d))) (t := (univ : Finset (Fin b)))]
    rw [hLoc,← Fin.sum_univ_eq_sum_range] at hRows
    simp only [ExactRelationRow,Fintype.sum_sum_type,Fintype.sum_prod_type,c,exactRowCoefficient,exactRowValue]
    simp_rw [sum_cubeEdge_reverse _ _ (hP₀ _),sum_cubeEdge_reverse _ _ (hD₀ _),sum_neg_distrib]
    linarith

end

end HarmoniousTrees.CompactDense
