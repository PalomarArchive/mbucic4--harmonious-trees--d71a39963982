module

public import HarmoniousTrees.IntegerLeafRestore
public import HarmoniousTrees.ManyBranches

@[expose] public section

/-!
The graph-level base case of the shallow-branch argument: the only nontrivial
branch is a star with centre `p`. Trivial branches at the root may be restored
using the checked integer leaf-extension lemma.
-/

namespace HarmoniousTrees

variable {V : Type*} [Finite V]

theorem rootedInteger_of_single_star_branch {G : SimpleGraph V} {g p : V} (hgp : G.Adj g p)
    (hRoot : ∀ v, G.Adj g v → v = p)
    (hLeaves : ∀ v, v ≠ g → v ≠ p → IsLeafAt G v p) :
    ∃ label : V → ℤ, Function.Injective label ∧ IsRootedIntegerLabelling G g label := by
  classical
  let S := {v : V // v ≠ g ∧ v ≠ p}
  let : Fintype S := Fintype.ofFinite _
  let rank := Fintype.equivFin S
  let label (v : V) : ℤ :=
    if hg : v = g then 0 else if hp : v = p then 1 else -((rank ⟨v, hg, hp⟩).val : ℤ) - 1
  have hGLabel : label g = 0 := by simp [label]
  have hPLabel : label p = 1 := by simp [label, hgp.ne.symm]
  have hLeafLabel (v : S) : label v.val = -((rank v).val : ℤ) - 1 := by
    have hg : v.val ≠ g := v.property.1
    have hp : v.val ≠ p := v.property.2
    simp [label, hg, hp]
  have hLeafNegative (v : S) : label v.val < 0 := by rw [hLeafLabel]; omega
  have hIfZero {v : V} (h : label v = 0) : v = g := by
    by_contra hg
    by_cases hp : v = p
    · rw [hp, hPLabel] at h
      omega
    · have hNeg := hLeafNegative ⟨v, hg, hp⟩
      change label v < 0 at hNeg
      omega
  have hIfOne {v : V} (h : label v = 1) : v = p := by
    by_contra hp
    by_cases hg : v = g
    · rw [hg, hGLabel] at h
      omega
    · have hNeg := hLeafNegative ⟨v, hg, hp⟩
      change label v < 0 at hNeg
      omega
  have hLabelInj : Function.Injective label := by
    intro u v h
    by_cases hug : u = g
    · exact hug.trans (hIfZero (h.symm.trans (hug ▸ hGLabel))).symm
    by_cases hup : u = p
    · exact hup.trans (hIfOne (h.symm.trans (hup ▸ hPLabel))).symm
    have hvg : v ≠ g := fun hv => hug (hIfZero (h.trans (hv ▸ hGLabel)))
    have hvp : v ≠ p := fun hv => hup (hIfOne (h.trans (hv ▸ hPLabel)))
    rw [hLeafLabel ⟨u, hug, hup⟩, hLeafLabel ⟨v, hvg, hvp⟩] at h
    have hRank : (rank ⟨u, hug, hup⟩).val = (rank ⟨v, hvg, hvp⟩).val := by omega
    exact congrArg Subtype.val (rank.injective (Fin.ext hRank))
  have hLeafColour (v : S) : label v.val + label p = -((rank v).val : ℤ) := by
    rw [hLeafLabel, hPLabel]
    omega
  have classify {u v : V} (hAdj : G.Adj u v) :
      (s(u, v) = s(g, p) ∧ label u + label v = 1) ∨
        ∃ w : S, s(u, v) = s(w.val, p) ∧ label u + label v = -((rank w).val : ℤ) := by
    by_cases hug : u = g
    · subst u
      obtain rfl := hRoot v hAdj
      exact Or.inl ⟨rfl, by rw [hGLabel, hPLabel, zero_add]⟩
    · by_cases hup : u = p
      · subst u
        by_cases hvg : v = g
        · subst v
          exact Or.inl ⟨Sym2.eq_swap, by rw [hGLabel, hPLabel, add_zero]⟩
        · exact Or.inr ⟨⟨v, hvg, hAdj.ne.symm⟩, Sym2.eq_swap,
            (add_comm _ _).trans (hLeafColour ⟨v, hvg, hAdj.ne.symm⟩)⟩
      · obtain rfl := (hLeaves u hug hup).2 v hAdj
        exact Or.inr ⟨⟨u, hug, hup⟩, rfl, hLeafColour ⟨u, hug, hup⟩⟩
  refine ⟨label, hLabelInj, hGLabel, fun _ _ h => Or.inl (hLabelInj h),
    fun _ _ _ _ hu hv => hLabelInj (hu.trans hv.symm), ?_, ?_⟩
  · apply (hasDistinctEdgeSums_iff G label).mpr
    intro u v a b huv hab hEq
    rcases classify huv with ⟨huv', hOne⟩ | ⟨i, huv', hi⟩
    · rcases classify hab with ⟨hab', _⟩ | ⟨j, _, hj⟩
      · exact huv'.trans hab'.symm
      · rw [hOne, hj] at hEq
        omega
    · rcases classify hab with ⟨_, hOne⟩ | ⟨j, hab', hj⟩
      · rw [hOne, hi] at hEq
        omega
      · rw [hi, hj] at hEq
        have he : i = j := rank.injective (Fin.ext (by omega))
        subst j
        exact huv'.trans hab'.symm
  · intro e he
    revert he
    refine e.inductionOn ?_
    intro u v he
    rcases classify he with ⟨_, hOne⟩ | ⟨i, _, hi⟩
    · exact ⟨p, by rw [hPLabel, edgeSum_mk, hOne]⟩
    · by_cases hZero : (rank i).val = 0
      · exact ⟨g, by rw [hGLabel, edgeSum_mk, hi, hZero]; simp⟩
      · let j : Fin (Fintype.card S) := ⟨(rank i).val - 1, (Nat.sub_le _ _).trans_lt (rank i).isLt⟩
        refine ⟨(rank.symm j).val, ?_⟩
        rw [hLeafLabel (rank.symm j), edgeSum_mk, hi, Equiv.apply_symm_apply]
        change -(((rank i).val - 1 : ℕ) : ℤ) - 1 = -((rank i).val : ℤ)
        omega

theorem rootedInteger_of_two_adjacent_centres {G : SimpleGraph V} {g p : V} (hgp : G.Adj g p)
    (hLeaves : ∀ v, v ≠ g → v ≠ p → IsLeafAt G v g ∨ IsLeafAt G v p) :
    ∃ label : V → ℤ, IsRootedIntegerLabelling G g label := by
  let S : Set V := {v | IsLeafAt G v g ∧ v ≠ p}
  have hgOld : g ∉ S := fun h => h.1.ne rfl
  have hpOld : p ∉ S := fun h => h.2 rfl
  let gOld : (Sᶜ : Set V) := ⟨g, hgOld⟩
  let pOld : (Sᶜ : Set V) := ⟨p, hpOld⟩
  let H := G.induce Sᶜ
  have hgAdj : H.Adj gOld pOld := hgp
  have hgUnique (v : (Sᶜ : Set V)) (hv : H.Adj gOld v) : v = pOld := by
    have hv' : G.Adj g v.val := hv
    apply Subtype.ext
    by_contra hne
    rcases hLeaves v.val hv'.ne.symm hne with h | h
    · exact v.property ⟨h, hne⟩
    · exact hgp.ne (h.2 _ hv'.symm)
  have hOtherLeaves (v : (Sᶜ : Set V)) (hg : v ≠ gOld) (hp : v ≠ pOld) :
      IsLeafAt H v pOld := by
    have hvG : v.val ≠ g := fun h => hg (Subtype.ext h)
    have hvP : v.val ≠ p := fun h => hp (Subtype.ext h)
    rcases hLeaves v.val hvG hvP with h | h
    · exact (v.property ⟨h, hvP⟩).elim
    · exact ⟨h.1, fun u hu => Subtype.ext (h.2 _ hu)⟩
  obtain ⟨old, _, hOld⟩ := rootedInteger_of_single_star_branch hgAdj hgUnique hOtherLeaves
  obtain ⟨label, hLabel, _⟩ := restoreIntegerLeavesAtRoot S gOld (fun _ hv => hv.1) old hOld
  exact ⟨label, hLabel⟩

/-- A leaf at the zero-labelled root can carry a second zero if colour zero is absent. -/
theorem rootedInteger_adjoin_second_zero {G : SimpleGraph V} {g p : V} (hLeaf : IsLeafAt G g p)
    (old : {v : V // v ≠ g} → ℤ) (hOldInj : Function.Injective old)
    (hOld : IsRootedIntegerLabelling (G.induce {v | v ≠ g}) ⟨p, hLeaf.ne.symm⟩ old)
    (hNZ : ∀ e ∈ (G.induce {v | v ≠ g}).edgeSet, edgeSum old e ≠ 0) :
    ∃ label : V → ℤ, IsRootedIntegerLabelling G g label := by
  classical
  let label (v : V) : ℤ := if hv : v ≠ g then old ⟨v, hv⟩ else 0
  have hRoot : label g = 0 := by simp [label]
  have agree (v : V) (hv : v ≠ g) : label v = old ⟨v, hv⟩ := by simp [label, hv]
  have hParent : label p = 0 := (agree p hLeaf.ne.symm).trans hOld.1
  have newEdge {u v : V} (he : G.Adj u v) (h : u = g ∨ v = g) :
      s(u, v) = s(g, p) ∧ label u + label v = 0 := by
    rcases h with rfl | rfl
    · obtain rfl := hLeaf.2 _ he
      exact ⟨rfl, by rw [hRoot, hParent, add_zero]⟩
    · obtain rfl := hLeaf.2 _ he.symm
      exact ⟨Sym2.eq_swap, by rw [hRoot, hParent, add_zero]⟩
  have oldNonzero {u v : V} (he : G.Adj u v) (hu : u ≠ g) (hv : v ≠ g) :
      label u + label v ≠ 0 := by
    rw [agree u hu, agree v hv]
    exact hNZ s(⟨u, hu⟩, ⟨v, hv⟩) he
  refine ⟨label, hRoot, ?_, ?_, ?_, ?_⟩
  · intro u v hEq
    by_cases hu : u = g
    · exact Or.inr (hu ▸ hRoot)
    · by_cases hv : v = g
      · exact Or.inr (hEq.trans (hv ▸ hRoot))
      · exact Or.inl (congrArg Subtype.val (hOldInj (by simpa only [agree u hu, agree v hv] using hEq)))
  · intro u v hu hv hU hV
    exact congrArg Subtype.val (hOldInj (by simpa only [agree u hu, agree v hv] using hU.trans hV.symm))
  · apply (hasDistinctEdgeSums_iff G label).mpr
    intro a b c d hab hcd hEq
    by_cases hAB : a = g ∨ b = g
    · obtain ⟨hABedge, hZero⟩ := newEdge hab hAB
      by_cases hCD : c = g ∨ d = g
      · exact hABedge.trans (newEdge hcd hCD).1.symm
      · push Not at hCD
        exact (oldNonzero hcd hCD.1 hCD.2 (hEq.symm.trans hZero)).elim
    · push Not at hAB
      by_cases hCD : c = g ∨ d = g
      · exact (oldNonzero hab hAB.1 hAB.2 (hEq.trans (newEdge hcd hCD).2)).elim
      · push Not at hCD
        have hab' : (G.induce {v | v ≠ g}).Adj ⟨a, hAB.1⟩ ⟨b, hAB.2⟩ := hab
        have hcd' : (G.induce {v | v ≠ g}).Adj ⟨c, hCD.1⟩ ⟨d, hCD.2⟩ := hcd
        rw [agree a hAB.1, agree b hAB.2, agree c hCD.1, agree d hCD.2] at hEq
        exact congrArg (Sym2.map Subtype.val)
          ((hasDistinctEdgeSums_iff _ _).mp hOld.2.2.2.1 hab' hcd' hEq)
  · intro e
    refine e.inductionOn ?_
    intro u v hAdj
    by_cases h : u = g ∨ v = g
    · exact ⟨g, hRoot.trans (newEdge hAdj h).2.symm⟩
    · push Not at h
      have he : s(⟨u, h.1⟩, ⟨v, h.2⟩) ∈ (G.induce {x | x ≠ g}).edgeSet := hAdj
      have hCover := hOld.2.2.2.2
      obtain ⟨⟨w, hwNot⟩, hw⟩ := hCover he
      exact ⟨w, by simpa only [agree w hwNot, agree u h.1, agree v h.2, edgeSum_mk] using hw⟩

/-- Repeat zero at the root when its only branch has at least three nontrivial subbranches. -/
theorem rootedInteger_of_one_branch_before_many {V : Type} [Finite V] {G : SimpleGraph V}
    (hG : G.IsTree) {g p : V} (hLeaf : IsLeafAt G g p)
    (hMany : 3 ≤ ({v : {u : V // u ≠ g} | (G.induce {u | u ≠ g}).Adj v ⟨p, hLeaf.ne.symm⟩ ∧
      ¬ IsLeafAt (G.induce {u | u ≠ g}) v ⟨p, hLeaf.ne.symm⟩} : Set {u : V // u ≠ g}).ncard) :
    ∃ label : V → ℤ, IsRootedIntegerLabelling G g label := by
  have hOldTree : (G.induce {u | u ≠ g}).IsTree := by
    apply induce_compl_leaves_isTree hG ({g} : Set V)
    · exact ⟨p, hLeaf.ne.symm⟩
    · intro v hv
      have hv' : v = g := hv
      subst v
      exact hLeaf.subsingleton_neighborSet
  obtain ⟨old, hOldInj, hOld, hNZ⟩ := rootedInteger_of_many_nonleaf_neighbours hOldTree _ hMany
  exact rootedInteger_adjoin_second_zero hLeaf old hOldInj hOld hNZ

end HarmoniousTrees
