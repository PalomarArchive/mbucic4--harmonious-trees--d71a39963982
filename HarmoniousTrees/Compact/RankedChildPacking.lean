module

public import HarmoniousTrees.Compact.RankGroups
public import HarmoniousTrees.Compact.ChildMatching

@[expose] public section

/-! Charge the remaining children after opposite matching to their original
rank weights. Removing equal reserves leaves the weighted difference unchanged. -/

namespace HarmoniousTrees.Compact

open scoped BigOperators

structure ReservedChildPacking (T : Type*) (weight : ℕ → ℕ) (pair : ℕ × ℕ) where
  reserve : ℕ
  left : List T
  right : List T
  leftWeight : left.length + reserve = weight pair.1
  rightWeight : right.length + reserve = weight pair.2
  packing : ChildPacking left right

namespace ReservedChildPacking

variable {T : Type*} {weight : ℕ → ℕ} {pair : ℕ × ℕ} (P : ReservedChildPacking T weight pair)

def unmatchedShifts (magnitude : ℤ) : List ℤ :=
  (P.packing.leftRest.map (fun _ => magnitude)) ++ (P.packing.rightRest.map (fun _ => -magnitude))

theorem unmatchedShifts_pos (hOrder : weight pair.2 ≤ weight pair.1) {magnitude : ℤ} (hm : 0 < magnitude) :
    ∀ a ∈ P.unmatchedShifts magnitude, 0 < a := by
  have hl : P.right.length ≤ P.left.length := by have := P.leftWeight; have := P.rightWeight; omega
  have h := P.packing.nonnegative_side_only hl
  simp only [unmatchedShifts, h, List.map_nil, List.append_nil]
  rintro a ha
  obtain ⟨_, _, rfl⟩ := List.mem_map.mp ha
  exact hm

theorem unmatchedShifts_sum (magnitude : ℤ) : (P.unmatchedShifts magnitude).sum =
    magnitude * ((weight pair.1 : ℤ) - (weight pair.2 : ℤ)) := by
  have hL := Int.ofNat_inj.mpr P.leftWeight
  have hR := Int.ofNat_inj.mpr P.rightWeight
  push_cast at hL hR
  rw [unmatchedShifts, List.sum_append, P.packing.remainder_shift,
    show (P.left.length : ℤ) - P.right.length = (weight pair.1 : ℤ) - weight pair.2 by omega]

end ReservedChildPacking

namespace GroupedRankPairs

variable {Index T : Type*} [Fintype Index] {classes : Index → Finset ℕ} {exceptions : Finset ℕ} {L : ℕ}
variable (P : GroupedRankPairs classes exceptions L) (weight : ℕ → ℕ)
variable (plan : ∀ pair : P.pairs, ReservedChildPacking T weight pair.val) (magnitude : ℕ → ℤ)

noncomputable def unmatchedChildrenShifts : List ℤ :=
  P.pairs.attach.toList.flatMap (fun p => (plan p).unmatchedShifts (magnitude p.val.1))

theorem unmatchedChildrenShifts_pos (hOrder : Antitone weight) (hMag : ∀ p ∈ P.pairs, 0 < magnitude p.1) :
    ∀ a ∈ P.unmatchedChildrenShifts weight plan magnitude, 0 < a := by
  intro a ha
  obtain ⟨p, _, hp⟩ := List.mem_flatMap.mp ha
  exact (plan p).unmatchedShifts_pos (hOrder (P.rankBounds p.val p.property).2.1.le) (hMag p.val p.property) a hp

private theorem sum_flatMap_int {A : Type*} (xs : List A) (f : A → List ℤ) :
    (xs.flatMap f).sum = (xs.map (fun x => (f x).sum)).sum := by
  induction xs with
  | nil => rfl
  | cons x xs ih => simp [ih]

theorem unmatchedChildrenShifts_sum :
    (P.unmatchedChildrenShifts weight plan magnitude).sum =
      ∑ p ∈ P.pairs, magnitude p.1 * ((weight p.1 : ℤ) - weight p.2) := by
  rw [unmatchedChildrenShifts, sum_flatMap_int, Finset.sum_map_toList]
  simp only [ReservedChildPacking.unmatchedShifts_sum]
  exact P.pairs.sum_attach (fun p => magnitude p.1 * ((weight p.1 : ℤ) - weight p.2))

theorem unmatchedChildrenShifts_bound (hOrder : Antitone weight) (hLast : weight (L + 1) = 0)
    {C : ℝ} (hC : 0 ≤ C) (hMag : ∀ p ∈ P.pairs, (magnitude p.1 : ℝ) ≤ C * p.1) :
    ((P.unmatchedChildrenShifts weight plan magnitude).sum : ℝ) ≤
      ((Fintype.card Index + exceptions.card : ℕ) : ℝ) * C * ∑ r ∈ Finset.Ico 1 (L + 1), (weight r : ℝ) := by
  rw [P.unmatchedChildrenShifts_sum weight plan magnitude]
  push_cast
  simpa only [Nat.cast_add] using P.weighted_surplus (fun r => (weight r : ℝ)) (fun r => (magnitude r : ℝ))
    (fun a b hab => by change (weight b : ℝ) ≤ (weight a : ℝ); exact_mod_cast hOrder hab)
    (by simp [hLast]) hC hMag

end GroupedRankPairs

end HarmoniousTrees.Compact
