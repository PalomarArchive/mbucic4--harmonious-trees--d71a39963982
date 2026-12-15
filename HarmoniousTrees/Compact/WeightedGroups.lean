module

public import HarmoniousTrees.Compact.RankGroups

@[expose] public section

/-! Turn the rank-pair bound into a bound on the total child displacement. -/

namespace HarmoniousTrees.Compact

open scoped BigOperators

variable {Index : Type*} [Fintype Index] {classes : Index → Finset ℕ} {exceptions : Finset ℕ} {L : ℕ}

namespace GroupedRankPairs

variable (P : GroupedRankPairs classes exceptions L)

def realEnds (p : ℕ × ℕ) (L : ℕ) : Finset ℕ :=
  if p.2 ≤ L then {p.1, p.2} else {p.1}

private theorem realEnds_iff {p : ℕ × ℕ} {r L : ℕ} (h : r ≤ L) :
    r ∈ realEnds p L ↔ p.1 = r ∨ p.2 = r := by
  by_cases hp : p.2 ≤ L
  · simp [realEnds, hp, eq_comm]
  · have hne : p.2 ≠ r := by omega
    simp [realEnds, hp, hne, eq_comm]

private theorem realEnds_range {p : ℕ × ℕ} (hp : p ∈ P.pairs) : realEnds p L ⊆ Finset.Icc 1 L := by
  obtain ⟨h1, h2, h3⟩ := P.rankBounds p hp
  intro r hr
  by_cases he : p.2 ≤ L
  · simp only [realEnds, ite_eq_left he, Finset.mem_insert, Finset.mem_singleton] at hr
    rcases hr with rfl | rfl <;> exact Finset.mem_Icc.mpr ⟨by omega, by omega⟩
  · have hr' : r = p.1 := by simpa [realEnds, he] using hr
    exact Finset.mem_Icc.mpr ⟨by omega, by omega⟩

theorem realEnds_partition :
    P.pairs.biUnion (fun p => realEnds p L) = Finset.Icc 1 L ∧
      (↑P.pairs : Set (ℕ × ℕ)).PairwiseDisjoint (fun p => realEnds p L) := by
  classical
  let ends (p : ℕ × ℕ) := realEnds p L
  have hUnion : P.pairs.biUnion ends = Finset.Icc 1 L := by
    ext r
    constructor
    · intro hr
      obtain ⟨p, hp, he⟩ := Finset.mem_biUnion.mp hr
      exact P.realEnds_range hp he
    · intro hr
      obtain ⟨p, ⟨hp, he⟩, _⟩ := P.cover r hr
      exact Finset.mem_biUnion.mpr ⟨p, hp, (realEnds_iff (Finset.mem_Icc.mp hr).2).mpr he⟩
  have hDisj : (↑P.pairs : Set (ℕ × ℕ)).PairwiseDisjoint ends := by
    intro p hp q hq hn
    apply Finset.disjoint_left.mpr
    intro r hP hQ
    have hr := P.realEnds_range hp hP
    have hmax := (Finset.mem_Icc.mp hr).2
    exact hn ((P.cover r hr).unique ⟨hp, (realEnds_iff hmax).mp hP⟩ ⟨hq, (realEnds_iff hmax).mp hQ⟩)
  exact ⟨hUnion, hDisj⟩

theorem realEnds_inventory :
    (P.pairs.toList.flatMap (fun p => (realEnds p L).toList)).Perm (Finset.Icc 1 L : Finset ℕ).toList := by
  obtain ⟨hUnion, hDisjoint⟩ := P.realEnds_partition
  have hNo : (P.pairs.toList.flatMap (fun p => (realEnds p L).toList)).Nodup := by
    apply List.nodup_flatMap.mpr
    refine ⟨fun p _ => Finset.nodup_toList _, ?_⟩
    exact (Finset.nodup_toList P.pairs).imp_of_mem (fun hp hq hn => by
      apply List.disjoint_left.mpr
      intro r hr hs
      exact Finset.disjoint_left.mp (hDisjoint (Finset.mem_toList.mp hp) (Finset.mem_toList.mp hq) hn)
        (Finset.mem_toList.mp hr) (Finset.mem_toList.mp hs))
  apply (List.perm_ext_iff_of_nodup hNo (Finset.nodup_toList _)).mpr
  intro r
  rw [Finset.mem_toList, ← hUnion, Finset.mem_biUnion, List.mem_flatMap]
  simp only [Finset.mem_toList]

theorem realEnds_flatMap {A : Type*} (f : ℕ → List A) (hLast : f (L + 1) = []) :
    (P.pairs.toList.flatMap (fun p => f p.1 ++ f p.2)).Perm
      ((Finset.Icc 1 L : Finset ℕ).toList.flatMap f) := by
  have hExpand : (P.pairs.toList.flatMap (fun p => f p.1 ++ f p.2)).Perm
      (P.pairs.toList.flatMap (fun p => (realEnds p L).toList.flatMap f)) := by
    apply List.Perm.flatMap_left
    intro p hp
    have hRank := P.rankBounds p (Finset.mem_toList.mp hp)
    by_cases hSecond : p.2 ≤ L
    · have hNe : p.1 ∉ ({p.2} : Finset ℕ) := by simp [hRank.2.1.ne]
      rw [realEnds, ite_eq_left hSecond]
      have he := (Finset.toList_insert hNe).flatMap_right f
      simpa only [Finset.toList_singleton, List.flatMap_cons, List.flatMap_nil, List.append_nil] using he.symm
    · have hEnd : p.2 = L + 1 := by omega
      simp [realEnds, hSecond, hEnd, hLast]
  have hPerm := P.realEnds_inventory.flatMap_right f
  rw [List.flatMap_assoc] at hPerm
  exact hExpand.trans hPerm

/-- Summing by ranks or by groups gives the same displacement, with final
singletons interpreted as paired to the zero-weight sentinel. -/
theorem weighted_identity (weight label magnitude : ℕ → ℝ) (hZero : weight (L + 1) = 0)
    (hLeft : ∀ p ∈ P.pairs, label p.1 = magnitude p.1)
    (hRight : ∀ p ∈ P.pairs, p.2 ≤ L → label p.2 = -magnitude p.1) :
    ∑ r ∈ Finset.Icc 1 L, label r * weight r =
      ∑ p ∈ P.pairs, magnitude p.1 * (weight p.1 - weight p.2) := by
  classical
  obtain ⟨hUnion, hDisj⟩ := P.realEnds_partition
  rw [← hUnion, Finset.sum_biUnion hDisj]
  apply Finset.sum_congr rfl
  intro p hp
  have hStrict := (P.rankBounds p hp).2.1
  by_cases hSecond : p.2 ≤ L
  · change (∑ r ∈ realEnds p L, label r * weight r) = _
    rw [realEnds, ite_eq_left hSecond, Finset.sum_insert (by simp [hStrict.ne]),
      Finset.sum_singleton, hLeft p hp, hRight p hp hSecond]
    ring
  · have hLast : p.2 = L + 1 := by have := (P.rankBounds p hp).2.2; omega
    change (∑ r ∈ realEnds p L, label r * weight r) = _
    rw [realEnds, ite_eq_right hSecond, Finset.sum_singleton, hLeft p hp, hLast, hZero, sub_zero]

theorem total_child_displacement (weight label magnitude : ℕ → ℝ) (hW : Antitone weight)
    (hZero : weight (L + 1) = 0) {C : ℝ} (hC : 0 ≤ C)
    (hMagnitude : ∀ p ∈ P.pairs, magnitude p.1 ≤ C * p.1)
    (hLeft : ∀ p ∈ P.pairs, label p.1 = magnitude p.1)
    (hRight : ∀ p ∈ P.pairs, p.2 ≤ L → label p.2 = -magnitude p.1) :
    ∑ r ∈ Finset.Icc 1 L, label r * weight r ≤
      ((Fintype.card Index + exceptions.card : ℕ) : ℝ) * C * ∑ r ∈ Finset.Ico 1 (L + 1), weight r := by
  rw [P.weighted_identity weight label magnitude hZero hLeft hRight]
  exact P.weighted_surplus weight magnitude hW hZero hC hMagnitude

end GroupedRankPairs

end HarmoniousTrees.Compact
