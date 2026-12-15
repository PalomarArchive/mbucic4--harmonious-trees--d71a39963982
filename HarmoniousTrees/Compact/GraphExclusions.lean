module

public import HarmoniousTrees.Compact.Marked
public import HarmoniousTrees.RootedOrientation

@[expose] public section

/-! A starting child can exclude its own provider pair, that of its parent,
and those of its provider children. -/

namespace HarmoniousTrees.RootedOrientation

variable {V : Type*} [DecidableEq V] {G : SimpleGraph V} {g : V}

def totalParent (O : RootedOrientation G g) (v : V) : V :=
  if hv : v ≠ g then O.parent ⟨v, hv⟩ else g

noncomputable def childOfEdge [Finite V] (O : RootedOrientation G g) (hG : G.IsTree) (e : G.edgeSet) : V :=
  ((O.edgeEquiv hG).symm e).val

theorem childOfEdge_mem [Finite V] (O : RootedOrientation G g) (hG : G.IsTree) (e : G.edgeSet) :
    O.childOfEdge hG e ∈ e.val := by
  let v := (O.edgeEquiv hG).symm e
  have he : O.edgeFromChild v = e := (O.edgeEquiv hG).apply_symm_apply e
  change v.val ∈ e.val
  rw [← he]
  change v.val ∈ s(v.val, O.parent v)
  exact Sym2.mem_iff.mpr (Or.inl rfl)

theorem adj_totalParent_or_totalParent [Finite V] (O : RootedOrientation G g) (hG : G.IsTree)
    {u v : V} (h : G.Adj u v) : O.totalParent u = v ∨ O.totalParent v = u := by
  obtain ⟨w, he⟩ := (O.edgeEquiv hG).surjective ⟨s(u, v), h⟩
  have he' : s(w.val, O.parent w) = s(u, v) := congrArg Subtype.val he
  rcases (Sym2.mk_eq_mk_iff (p := (w.val, O.parent w)) (q := (u, v))).mp he' with hh | hh
  · have hU : w.val = u := congrArg Prod.fst hh
    have hV : O.parent w = v := congrArg Prod.snd hh
    refine Or.inl ?_
    subst u
    simpa [totalParent, w.property] using hV
  · have hV : w.val = v := congrArg Prod.fst hh
    have hU : O.parent w = u := congrArg Prod.snd hh
    refine Or.inr ?_
    subst v
    simpa [totalParent, w.property] using hU

end HarmoniousTrees.RootedOrientation

namespace HarmoniousTrees.Compact

variable {V P : Type*} [DecidableEq V] [DecidableEq P] [Fintype V] {G : SimpleGraph V} [DecidableRel G.Adj] {g : V}

def adjacentProviderPairs (providers : Finset V) (owner : V → P) (x : V) : Finset P :=
  (providers.filter fun v => v = x ∨ G.Adj v x).image owner

theorem adjacentProviderPairs_card (O : RootedOrientation G g) (hG : G.IsTree)
    (providers : Finset V) (owner : V → P) (x : V) {B m : ℕ}
    (hOrdinary : x ∉ exceptionalParents Finset.univ providers O.totalParent B m) :
    (adjacentProviderPairs (G := G) providers owner x).card ≤ 2 + 16 * m / B := by
  let children := providerChildren providers O.totalParent x
  have hSmall : children.card ≤ 16 * m / B := by
    simpa [children, exceptionalParents] using hOrdinary
  have hSubset : (providers.filter fun v => v = x ∨ G.Adj v x) ⊆ insert x (insert (O.totalParent x) children) := by
    intro v hv
    obtain ⟨hProvider, he | hadj⟩ := Finset.mem_filter.mp hv
    · exact Finset.mem_insert.mpr (Or.inl he)
    · rcases O.adj_totalParent_or_totalParent hG hadj with hChild | hParent
      · exact Finset.mem_insert_of_mem (Finset.mem_insert_of_mem (Finset.mem_filter.mpr ⟨hProvider, hChild⟩))
      · exact Finset.mem_insert_of_mem (Finset.mem_insert.mpr (Or.inl hParent.symm))
  have h := (Finset.card_insert_le x (insert (O.totalParent x) children)).trans
    (Nat.add_le_add_right (Finset.card_insert_le (O.totalParent x) children) 1)
  exact Finset.card_image_le.trans ((Finset.card_le_card hSubset).trans (h.trans (by omega)))

end HarmoniousTrees.Compact
