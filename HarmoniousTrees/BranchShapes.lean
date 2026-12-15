module

public import HarmoniousTrees.RootedOrientation

@[expose] public section

/-!
Structural choices used in the rooted integer labelling, including the deepest
fork in the two-branch case and uniqueness of the spine when no fork exists.
-/

namespace HarmoniousTrees.RootedOrientation

variable {V : Type*} {G : SimpleGraph V} {root : V}

def Internal (O : RootedOrientation G root) (v : V) : Prop :=
  ∃ w : {x : V // x ≠ root}, O.parent w = v

def Fork (O : RootedOrientation G root) (v : V) : Prop :=
  ∃ u w : {x : V // x ≠ root}, u ≠ w ∧ O.parent u = v ∧ O.parent w = v ∧
    O.Internal u.val ∧ O.Internal w.val

theorem internal_iff_not_leafAt_parent [Finite V] (hG : G.IsTree)
    (O : RootedOrientation G root) (v : {x : V // x ≠ root}) :
    O.Internal v.val ↔ ¬ IsLeafAt G v.val (O.parent v) := by
  constructor
  · rintro ⟨w, hw⟩ hLeaf
    have hAdj := (O.adjacent w).symm
    rw [hw] at hAdj
    have he := hLeaf.2 _ hAdj
    have hvDist := O.parentDistance v
    have hwDist := O.parentDistance w
    rw [hw, he] at hwDist
    omega
  · intro hLeaf
    by_contra hn
    apply hLeaf
    refine ⟨O.adjacent v, ?_⟩
    intro u hAdj
    obtain ⟨w, he, _⟩ := O.edge_is_parent_edge hG ⟨s(v.val, u), hAdj⟩
    have hEdge : s(w.val, O.parent w) = s(v.val, u) := congrArg Subtype.val he
    rcases (Sym2.mk_eq_mk_iff (p := (w.val, O.parent w)) (q := (v.val, u))).mp hEdge with he | he
    · have hwv : w = v := Subtype.ext (congrArg Prod.fst he)
      exact (congrArg Prod.snd he).symm.trans (congrArg O.parent hwv)
    · exact (hn ⟨w, congrArg Prod.snd he⟩).elim

/-- At a deepest fork in a downward closed region, neither child can itself be a fork. -/
theorem exists_deepest_fork [Fintype V] (O : RootedOrientation G root) (region : Set V)
    (hClosed : ∀ w : {x : V // x ≠ root}, O.parent w ∈ region → w.val ∈ region)
    (hExists : ∃ p ∈ region, O.Fork p) :
    ∃ p ∈ region, O.Fork p ∧ ∀ w : {x : V // x ≠ root}, O.parent w = p → ¬ O.Fork w.val := by
  classical
  let forks := Finset.univ.filter fun p => p ∈ region ∧ O.Fork p
  have hNonempty : forks.Nonempty := by
    obtain ⟨p, hp, hf⟩ := hExists
    exact ⟨p, Finset.mem_filter.mpr ⟨Finset.mem_univ _, hp, hf⟩⟩
  obtain ⟨p, hp, hMax⟩ := Finset.exists_mem_eq_sup forks hNonempty (fun v => G.dist v root)
  obtain ⟨hReg, hFork⟩ := (Finset.mem_filter.mp hp).2
  refine ⟨p, hReg, hFork, ?_⟩
  intro w hw hW
  have hwReg := hClosed w (by simpa [hw] using hReg)
  have hwIn : w.val ∈ forks := Finset.mem_filter.mpr ⟨Finset.mem_univ _, hwReg, hW⟩
  have hLe := Finset.le_sup (f := fun v => G.dist v root) hwIn
  rw [hMax] at hLe
  have hDist := O.parentDistance w
  rw [hw] at hDist
  omega

/-- Below a non-fork, select its nonleaf child if one exists, or any child otherwise. -/
theorem select_child (O : RootedOrientation G root) {v : V} (hv : O.Internal v)
    (hNoFork : ¬ O.Fork v) :
    ∃ w : {x : V // x ≠ root}, O.parent w = v ∧
      ∀ u : {x : V // x ≠ root}, O.parent u = v → u ≠ w → ¬ O.Internal u.val := by
  classical
  by_cases h : ∃ w : {x : V // x ≠ root}, O.parent w = v ∧ O.Internal w.val
  · obtain ⟨w, hw, hwInternal⟩ := h
    exact ⟨w, hw, fun u hu hNe huInternal => hNoFork ⟨u, w, hNe, hu, hw, huInternal, hwInternal⟩⟩
  · obtain ⟨w, hw⟩ := hv
    exact ⟨w, hw, fun u hu _ huInternal => h ⟨u, hu, huInternal⟩⟩

/-- A leaf neighbouring the root is the sole vertex of its branch. -/
theorem branch_vertex_eq_of_leafRoot (O : RootedOrientation G root) (b : O.Branch)
    (hLeaf : IsLeafAt G b.val.val root) (v : O.BranchVertex b) : v = O.branchRoot b := by
  have hAt (d : ℕ) : ∀ w : {x : V // x ≠ root}, G.dist w.val root = d →
      O.branchOf w = b → w = b.val := by
    induction d using Nat.strong_induction_on with
    | ind d ih =>
      intro w hw hBranch
      by_cases hp : O.parent w = root
      · let br : O.Branch := ⟨w, hp⟩
        have he : br = b := (O.branchOf_child br).symm.trans hBranch
        exact congrArg (fun x : O.Branch => x.val) he
      · let p : {x : V // x ≠ root} := ⟨O.parent w, hp⟩
        have hDepth : G.dist p.val root < d := by
          have hDist := O.parentDistance w
          change G.dist (O.parent w) root < d
          omega
        have hpBranch : O.branchOf p = b := (O.branchOf_parent w hp).trans hBranch
        have hpEq : p = b.val := ih _ hDepth p rfl hpBranch
        have hAdj := O.adjacent w
        change G.Adj w.val p.val at hAdj
        rw [hpEq] at hAdj
        exact (w.property (hLeaf.2 _ hAdj.symm)).elim
  exact Subtype.ext (hAt _ v.val rfl v.property)

/-- In a branch with no forks, there is at most one internal vertex at each depth. -/
theorem spine_unique_at_depth (O : RootedOrientation G root) (b : O.Branch)
    (hNoFork : ∀ v : O.BranchVertex b, ¬ O.Fork v.val.val) :
    ∀ u v : O.BranchVertex b, O.Internal u.val.val → O.Internal v.val.val →
      O.branchRank u = O.branchRank v → u = v := by
  have hAtDepth (d : ℕ) : ∀ u v : O.BranchVertex b, O.Internal u.val.val → O.Internal v.val.val →
      O.branchRank u = d → O.branchRank v = d → u = v := by
    induction d using Nat.strong_induction_on with
    | ind d ih =>
      intro u v hu hv huDepth hvDepth
      by_cases hRoot : u = O.branchRoot b
      · subst u
        by_contra hNe
        have hvLt := O.branchRoot_rank_lt (fun h => hNe h.symm)
        omega
      · have hNotRoot : v ≠ O.branchRoot b := by
          intro he
          have huLt := O.branchRoot_rank_lt hRoot
          rw [he] at hvDepth
          omega
        have hup := O.parent_ne_root_of_ne_branchRoot hRoot
        have hvp := O.parent_ne_root_of_ne_branchRoot hNotRoot
        let upar := O.branchParent u hup
        let vpar := O.branchParent v hvp
        have huEq : O.branchRank upar + 1 = d := (O.parentDistance u.val).trans huDepth
        have hvEq : O.branchRank vpar + 1 = d := (O.parentDistance v.val).trans hvDepth
        have hupar : O.Internal upar.val.val := ⟨u.val, rfl⟩
        have hvpar : O.Internal vpar.val.val := ⟨v.val, rfl⟩
        have hp : upar = vpar := ih (O.branchRank upar) (by omega) upar vpar hupar hvpar rfl (by omega)
        by_contra hNe
        have hVal : O.parent v.val = upar.val.val := congrArg (fun w : O.BranchVertex b => w.val.val) hp.symm
        exact hNoFork upar ⟨u.val, v.val, fun h => hNe (Subtype.ext h), rfl, hVal, hu, hv⟩
  intro u v hu hv he
  exact hAtDepth (O.branchRank v) u v hu hv he rfl

end HarmoniousTrees.RootedOrientation
