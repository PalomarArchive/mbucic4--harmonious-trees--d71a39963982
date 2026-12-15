module

public import HarmoniousTrees.Compact.PaletteRelationWords
public import HarmoniousTrees.Compact.PaletteTradeLoad

@[expose] public section

/-! Bound the total number of occurrences of each type in the signed catalogue. -/

namespace HarmoniousTrees.Compact

open Finset CubeTransfers CompactDense TradeWalk

variable {I : Type*} [DecidableEq I] {n r D dim : ℕ} [NeZero n]

private theorem cubeEdge_first_load (f : Cube dim → ℕ) :
    (∑ e : CubeEdge dim, f e.val.1) = dim * ∑ x, f x := by
  classical
  let e : CubeEdge dim ≃ (Σ x : Cube dim, neighbours dim x) :=
    ⟨fun p => ⟨p.val.1, ⟨p.val.2, (mem_neighbours dim p.val.1 p.val.2).mpr p.property⟩⟩,
      fun p => ⟨(p.1, p.2.val), (mem_neighbours dim p.1 p.2.val).mp p.2.property⟩,
      fun _ => rfl, fun _ => rfl⟩
  calc
    _ = ∑ p : (Σ x : Cube dim, neighbours dim x), f p.1 := Fintype.sum_equiv e _ _ (fun _ => rfl)
    _ = _ := by
      rw [Fintype.sum_sigma, mul_sum]
      apply sum_congr rfl
      intro x _
      simp

private theorem cubeEdge_incident_load (f : Cube dim → ℕ) :
    (∑ e : CubeEdge dim, (f e.val.1 + f e.val.2)) = 2 * dim * ∑ x, f x := by
  classical
  let swap : CubeEdge dim ≃ CubeEdge dim :=
    ⟨fun e => ⟨e.val.swap, (adj_symmetric dim e.val.1 e.val.2).mp e.property⟩,
      fun e => ⟨e.val.swap, (adj_symmetric dim e.val.1 e.val.2).mp e.property⟩,
      fun e => by cases e; rfl, fun e => by cases e; rfl⟩
  have h := Fintype.sum_equiv swap (fun e => f e.val.2) (fun e => f e.val.1) (fun _ => rfl)
  rw [sum_add_distrib, h, cubeEdge_first_load]
  ring

theorem palette_catalogue_load_le (shift : I → ZMod n) (hr : 0 < r)
    (mark : Cube dim → Option I) (fallback : I) (representative : Cube dim → I)
    (group : ∀ x : Cube dim, ∀ j : Fin D, DigitPathGroup shift ((r ^ j.val) • (1 : ZMod n)))
    (i : I) :
    let digitLoad (x : Cube dim) := ∑ j : Fin D, wordOccurrences (group x j).word i
    let baseLoad (x : Cube dim) := (if representative x = i then 1 else 0) + digitLoad x
    (∑ tok : PaletteTradeToken r D mark,
      wordOccurrences (paletteTokenWord shift mark fallback representative group tok) i) ≤
      2 * ((univ.filter fun x => mark x = some i).card) +
        ((6 + 8 * D + (4 + 16 * D) * dim) * r) * ∑ x, baseLoad x := by
  classical
  intro digitLoad baseLoad
  let active (x : Cube dim) := (mark x).isSome
  let input (x : Cube dim) := (mark x).getD fallback
  let occ (row : PaletteRelationRow dim D) :=
    wordOccurrences (paletteRelationWord shift input representative group row) i
  have hSign (row : PaletteRelationRow dim D) (sign : Bool) :
      wordOccurrences (signedPaletteRelationWord shift input representative group row sign) i = occ row := by
    cases sign <;> simp [signedPaletteRelationWord, occ, wordOccurrences_negate]
  have hSum : (∑ t : PaletteTradeToken r D mark,
      wordOccurrences (paletteTokenWord shift mark fallback representative group t) i) =
      ∑ row : PaletteRelationRow dim D, 2 * paletteRelationCapacity r active row * occ row := by
    rw [Fintype.sum_sigma]
    apply sum_congr rfl
    intro row _
    calc
      _ = ∑ _ : Fin (paletteRelationCapacity r active row) × Bool, occ row := by
        exact sum_congr rfl (fun t _ => hSign row t.2)
      _ = _ := by simp [Nat.mul_comm 2]
  have hBase (x : Cube dim) : digitLoad x ≤ baseLoad x := Nat.le_add_left _ _
  have hPart (x : Cube dim) (j : Fin D) : wordOccurrences (group x j).word i ≤ baseLoad x :=
    (single_le_sum (fun _ _ => Nat.zero_le _) (mem_univ j)).trans (hBase x)
  have hInput (x : Cube dim) :
      2 * paletteRelationCapacity (D := D) r active (.inl x) * occ (.inl x) ≤
        2 * (if mark x = some i then 1 else 0) + 4 * r * baseLoad x := by
    cases he : mark x with
    | none => simp [paletteRelationCapacity, active, he]
    | some a =>
      have h := paletteUnitTrade_occurrences_le shift hr (group x) (group x) a (representative x) i
      have hRep : (if representative x = i then 1 else 0) ≤
          r * (if representative x = i then 1 else 0) := by
        exact (Nat.one_mul _).symm.le.trans (Nat.mul_le_mul_right _ hr)
      simp only [paletteRelationCapacity, active, he, Option.isSome_some, ite_true,
        occ, paletteRelationWord, input, Option.getD_some, Option.some.injEq, mul_one]
      change wordOccurrences (paletteUnitTrade shift r D (group x) (group x) a (representative x)) i ≤
        _ + _ + r * (digitLoad x + digitLoad x) at h
      dsimp only [baseLoad]
      refine (Nat.mul_le_mul_left 2 h).trans ?_
      have hDouble : (if representative x = i then 1 else 0) ≤
          2 * (r * (if representative x = i then 1 else 0)) :=
        hRep.trans (Nat.le_mul_of_pos_left _ (by decide))
      nlinarith only [hDouble]
  have hModulus (x : Cube dim) :
      2 * paletteRelationCapacity (D := D) r active (.inr (.inl x)) * occ (.inr (.inl x)) ≤ 2 * r * baseLoad x := by
    simp only [paletteRelationCapacity, occ, paletteRelationWord, mul_one]
    exact Nat.mul_le_mul_left 2 ((batchedDigitWord_occurrences_le shift 1 hr n (group x) i).trans
      (Nat.mul_le_mul_left _ (hBase x))) |>.trans_eq (mul_assoc ..).symm
  have hCarry (j : Fin D) (x : Cube dim) :
      2 * paletteRelationCapacity r active (.inr (.inr (.inl (j, x)))) *
        occ (.inr (.inr (.inl (j, x)))) ≤ 8 * r * baseLoad x := by
    by_cases hj : j.val + 1 < D
    · simp only [paletteRelationCapacity, occ, paletteRelationWord, ite_eq_left hj, dite_eq_left hj,
        wordOccurrences_append, DigitPathGroup.occurrences_batchedWord, wordOccurrences_negate]
      have h₁ := Nat.mul_le_mul_left r (hPart x j)
      have h₂ := (hPart x ⟨j.val + 1, hj⟩).trans (Nat.le_mul_of_pos_left _ hr)
      nlinarith
    · simp [paletteRelationCapacity, hj]
  have hUnitEdge (u : Unit) (e : CubeEdge dim) :
      2 * paletteRelationCapacity (D := D) r active (.inr (.inr (.inr (.inl (u, e))))) *
        occ (.inr (.inr (.inr (.inl (u, e))))) ≤ 2 * r * (baseLoad e.val.1 + baseLoad e.val.2) := by
    have h := paletteUnitTrade_occurrences_le shift hr (group e.val.2) (group e.val.1)
      (representative e.val.2) (representative e.val.1) i
    let f (x : Cube dim) : ℕ := if representative x = i then 1 else 0
    have hf (x : Cube dim) : f x ≤ r * f x := (Nat.one_mul _).symm.le.trans (Nat.mul_le_mul_right _ hr)
    change wordOccurrences (paletteUnitTrade shift r D (group e.val.2) (group e.val.1)
      (representative e.val.2) (representative e.val.1)) i ≤
      f e.val.2 + f e.val.1 + r * (digitLoad e.val.2 + digitLoad e.val.1) at h
    simp only [paletteRelationCapacity, occ, paletteRelationWord, mul_one]
    change _ ≤ 2 * r * ((f e.val.1 + digitLoad e.val.1) + (f e.val.2 + digitLoad e.val.2))
    nlinarith [hf e.val.1, hf e.val.2]
  have hDigitEdge (j : Fin D) (e : CubeEdge dim) :
      2 * paletteRelationCapacity r active (.inr (.inr (.inr (.inr (j, e))))) *
        occ (.inr (.inr (.inr (.inr (j, e))))) ≤ 8 * r * (baseLoad e.val.1 + baseLoad e.val.2) := by
    simp only [paletteRelationCapacity, occ, paletteRelationWord, wordOccurrences_append, wordOccurrences_negate]
    calc
      _ = 8 * r * (wordOccurrences (group e.val.2 j).word i + wordOccurrences (group e.val.1 j).word i) := by ring
      _ ≤ _ := by rw [add_comm (baseLoad e.val.1)]; exact Nat.mul_le_mul_left _ (Nat.add_le_add (hPart _ _) (hPart _ _))
  rw [hSum]
  simp only [PaletteRelationRow, ExactRelationRow, Fintype.sum_sum_type, Fintype.sum_prod_type]
  refine (Nat.add_le_add (sum_le_sum (fun x _ => hInput x)) (Nat.add_le_add
    (sum_le_sum (fun x _ => hModulus x)) (Nat.add_le_add
    (sum_le_sum (fun j _ => sum_le_sum (fun x _ => hCarry j x))) (Nat.add_le_add
    (sum_le_sum (fun u _ => sum_le_sum (fun e _ => hUnitEdge u e)))
    (sum_le_sum (fun j _ => sum_le_sum (fun e _ => hDigitEdge j e))))))).trans_eq ?_
  simp only [← mul_sum, cubeEdge_incident_load]
  simp only [sum_add_distrib, ← mul_sum, sum_ite, sum_const, nsmul_eq_mul,
    card_univ, Fintype.card_fin, Fintype.card_unit, Nat.cast_id, one_mul, mul_one]
  ring

end HarmoniousTrees.Compact
