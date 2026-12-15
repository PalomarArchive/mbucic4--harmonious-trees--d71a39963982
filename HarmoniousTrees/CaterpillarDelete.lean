module

public import HarmoniousTrees.BoundedRoutingDelete

@[expose] public section

/-! A caterpillar spine and the off-spine condition survive deletion of an
off-spine leaf. -/

namespace HarmoniousTrees

variable {V : Type*} {G : SimpleGraph V} {g b leaf : V}

theorem exists_direct_leaf_outside_path [Finite V] (hTree : G.IsTree)
    (p : G.Walk g b) (hp : p.IsPath) (hLeaves : 2 ≤ (leafNeighbours G g).ncard) :
    ∃ leaf, IsLeafAt G leaf g ∧ leaf ∉ p.support := by
  classical
  have hCard : 1 < (directLeavesFinset G g).card := by
    rw [directLeavesFinset_card]
    omega
  obtain ⟨a, ha, c, hc, hne⟩ := Finset.one_lt_card.mp hCard
  have ha' := mem_directLeavesFinset.mp ha
  have hc' := mem_directLeavesFinset.mp hc
  by_cases hap : a ∈ p.support
  · refine ⟨c, hc', fun hcp => hne ?_⟩
    exact (hTree.isAcyclic.eq_snd_of_adj_start hp ha'.1.symm hap).trans
      (hTree.isAcyclic.eq_snd_of_adj_start hp hc'.1.symm hcp).symm
  · exact ⟨a, ha', hap⟩

theorem caterpillar_path_after_delete (p : G.Walk g b) (hp : p.IsPath)
    (hOff : ∀ w ∉ p.support, (G.neighborSet w).Subsingleton) (hl : leaf ∉ p.support) :
    let H := G.induce {w | w ≠ leaf}
    ∃ (g' b' : {w : V // w ≠ leaf}) (p' : H.Walk g' b'), p'.IsPath ∧
      ∀ w ∉ p'.support, (H.neighborSet w).Subsingleton := by
  have hRetain (w : V) (hw : w ∈ p.support) : w ∈ ({v | v ≠ leaf} : Set V) :=
    fun he => hl (he ▸ hw)
  let lifted := p.induce {w | w ≠ leaf} hRetain
  refine ⟨_, _, lifted, SimpleGraph.Walk.isPath_induce.mpr hp, ?_⟩
  intro w hw a ha c hc
  have hOutside : w.val ∉ p.support := by
    intro hIn
    apply hw
    rw [SimpleGraph.Walk.support_induce, List.mem_attachWith]
    exact hIn
  exact Subtype.ext (hOff w.val hOutside ha hc)

end HarmoniousTrees
