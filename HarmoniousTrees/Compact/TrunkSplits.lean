module

public import HarmoniousTrees.Compact.ForestCut

@[expose] public section

/-! The number of split points on the ordinary trunk is controlled by its
leaves and the distinguished vertices. -/

namespace HarmoniousTrees.Compact.ParentDepth

open scoped BigOperators

variable {V : Type*} [Fintype V] [DecidableEq V] (P : ParentDepth V)

def trunkChildren (D : Finset V) (v : V) : Finset V :=
  (D.erase P.root).filter (fun u => P.parent u = v)

def terminalVertices (D : Finset V) : Finset V :=
  D.filter (fun v => (P.trunkChildren D v).card = 0)

def branchingVertices (D : Finset V) : Finset V :=
  D.filter (fun v => 2 ≤ (P.trunkChildren D v).card)

def splitVertices (D H : Finset V) : Finset V :=
  H ∪ P.terminalVertices D ∪ P.branchingVertices D

theorem terminalVertices_trunk (H ends : Finset V) :
    P.terminalVertices (P.trunk H ends) = P.trunkLeaves H ends := by
  classical
  ext v
  simp only [terminalVertices,trunkLeaves,Finset.mem_filter]
  refine and_congr_right fun _ => ⟨?_,?_⟩
  · intro h u hu hd he
    have hne : u ≠ P.root := fun e => by simp [e,P.root_depth] at hd
    have hMem : u ∈ P.trunkChildren (P.trunk H ends) v :=
      Finset.mem_filter.mpr ⟨Finset.mem_erase.mpr ⟨hne,hu⟩,he⟩
    exact (Finset.notMem_empty u) ((Finset.card_eq_zero.mp h) ▸ hMem)
  · intro h
    apply Finset.card_eq_zero.mpr
    apply Finset.eq_empty_iff_forall_notMem.mpr
    intro u hu
    obtain ⟨hIn,he⟩ := Finset.mem_filter.mp hu
    obtain ⟨hne,hIn'⟩ := Finset.mem_erase.mp hIn
    have hd : 0 < P.depth u := Nat.pos_of_ne_zero (fun h => hne (P.eq_root u h))
    exact h u hIn' hd he

theorem trunkChildren_count (D : Finset V) (hg : P.root ∈ D)
    (hClosed : ∀ v ∈ D, 0 < P.depth v → P.parent v ∈ D) :
    (∑ v ∈ D,(P.trunkChildren D v).card) + 1 = D.card := by
  simp only [trunkChildren]
  rw [Finset.sum_card_fiberwise_eq_card_filter]
  have hEq : (D.erase P.root).filter (fun v => P.parent v ∈ D) = D.erase P.root := by
    ext v
    refine Finset.mem_filter.trans (and_iff_left_of_imp (fun hv => ?_))
    obtain ⟨hne,hv'⟩ := Finset.mem_erase.mp hv
    exact hClosed v hv' (Nat.pos_of_ne_zero (fun h => hne (P.eq_root v h)))
  rw [hEq]
  exact Finset.card_erase_add_one hg

theorem branching_le_terminal (D : Finset V) (hg : P.root ∈ D)
    (hClosed : ∀ v ∈ D, 0 < P.depth v → P.parent v ∈ D) :
    (P.branchingVertices D).card+1 ≤ (P.terminalVertices D).card := by
  classical
  let deg (v : V) := (P.trunkChildren D v).card
  let nonterminal := D.filter (fun v => 0 < deg v)
  let branching := D.filter (fun v => 2 ≤ deg v)
  have hCount : nonterminal.card+branching.card ≤ ∑ v ∈ D,deg v := calc
    _ = ∑ v ∈ D, ((if 0 < deg v then (1:ℕ) else 0)+(if 2 ≤ deg v then (1:ℕ) else 0)) := by
      simp [Finset.sum_add_distrib, nonterminal, branching]
    _ ≤ _ := Finset.sum_le_sum (by
      intro v _
      split_ifs <;> omega)
  have hPartition : nonterminal.card+(P.terminalVertices D).card = D.card := by
    simpa only [nonterminal,terminalVertices,deg,not_lt,Nat.le_zero] using
      Finset.card_filter_add_card_filter_not (s := D) (p := fun v => 0 < deg v)
  have hDeg := P.trunkChildren_count D hg hClosed
  change (∑ v ∈ D,deg v)+1 = D.card at hDeg
  change branching.card+1 ≤ _
  omega

theorem splitVertices_card (D H : Finset V) (hg : P.root ∈ D)
    (hClosed : ∀ v ∈ D, 0 < P.depth v → P.parent v ∈ D) :
    (P.splitVertices D H).card ≤ H.card+2*(P.terminalVertices D).card := by
  have hBranch := P.branching_le_terminal D hg hClosed
  have h₁ := Finset.card_union_le H (P.terminalVertices D)
  have h₂ := Finset.card_union_le (H ∪ P.terminalVertices D) (P.branchingVertices D)
  unfold splitVertices
  omega

theorem single_trunk_child_of_not_split {D H : Finset V} {v : V} (hv : v ∈ D)
    (h : v ∉ P.splitVertices D H) : (P.trunkChildren D v).card = 1 := by
  have hTerminal : (P.trunkChildren D v).card ≠ 0 := fun he =>
    h (Finset.mem_union_left _ (Finset.mem_union_right _ (Finset.mem_filter.mpr ⟨hv,he⟩)))
  have hBranch : ¬ 2 ≤ (P.trunkChildren D v).card := fun he =>
    h (Finset.mem_union_right _ (Finset.mem_filter.mpr ⟨hv,he⟩))
  omega

end HarmoniousTrees.Compact.ParentDepth
