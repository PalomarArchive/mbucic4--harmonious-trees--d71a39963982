module

public import HarmoniousTrees.Compact.DenseTreeParents
public import HarmoniousTrees.Compact.DenseStarAllocation
public import HarmoniousTrees.Compact.DenseStarEmbedding
public import HarmoniousTrees.Compact.DenseStarCost

@[expose] public section

/-! Groups of children whose unique earlier neighbours lie in the initial core. -/

open Finset
open scoped BigOperators Classical ZMod

namespace HarmoniousTrees.CompactDense

noncomputable section

variable {V : Type*} [Fintype V] [DecidableEq V] {T : SimpleGraph V} [DecidableRel T.Adj]
    {r : V} {M : ℕ} {S stars H : Finset V} {n : ℕ} [NeZero n]

structure StarField (T : SimpleGraph V) (S stars H : Finset V) where
  sub : H ⊆ S
  owner : V → H
  fresh : Disjoint stars S
  parent : ∀ v ∈ stars, T.Adj v (owner v).val
  single : ∀ v ∈ stars, ∀ w ∈ S ∪ stars, T.Adj v w → w = (owner v).val

namespace StarField

variable (F : StarField T S stars H)

def centre (i : H) : S := ⟨i.val,F.sub i.property⟩

def children (i : H) := positionsFor stars F.owner i

def quota (i : H) := (F.children i).card

theorem total : (∑ i, F.quota i) = stars.card := by
  simpa [quota,children,positionsFor] using sum_card_fiberwise_eq_card_filter stars univ F.owner

theorem apart (i j : H) (h : i ≠ j) : Disjoint (F.children i) (F.children j) :=
  disjoint_left.mpr fun _ hi hj => h ((mem_filter.mp hi).2.symm.trans (mem_filter.mp hj).2)

theorem within (i : H) : F.children i ⊆ stars := filter_subset _ _

theorem edge (i : H) (v) (hv : v ∈ F.children i) : T.Adj v (F.centre i).val := by
  obtain ⟨hs,he⟩ := mem_filter.mp hv
  subst i
  exact F.parent v hs

theorem only (i : H) (v) (hv : v ∈ F.children i) (w)
    (hw : w ∈ S ∨ ∃ j, w ∈ F.children j) (ha : T.Adj v w) : w = (F.centre i).val := by
  obtain ⟨hs,he⟩ := mem_filter.mp hv
  subst i
  apply F.single v hs w _ ha
  rcases hw with h|⟨j,h⟩
  · exact mem_union_left _ h
  · exact mem_union_right _ (F.within j h)

theorem assign (f : V → ZMod n) (hPart : DensePartial T S f)
    (positions : H → Finset (ZMod n)) (π : ZMod n ≃ ZMod n)
    (hPositions : ∀ i j, i ≠ j → Disjoint (positions i) (positions j))
    (hPlan : ∀ i, (positions i).card ≤ F.quota i)
    (R : Finset (ZMod n))
    (hLayout : ∀ i x, x ∈ positions i → x ∈ R ∧ π x = x+f (F.centre i))
    (hLabel : ∀ i x, x ∈ positions i → x ∉ S.image f)
    (hColour : ∀ i x, x ∈ positions i → π x ∉ denseUsedColours T S f) :
    ∃ (filled : Finset V) (g : V → ZMod n), filled ⊆ stars ∧ filled.card = ∑ i, (positions i).card ∧
      DensePartial T (S ∪ filled) g ∧ (∀ v ∈ S, g v = f v) ∧
      DenseStarFootprint T S (S ∪ filled) f g R (R.map π.toEmbedding) ∧
      ∀ v ∈ filled, g v ∈ R := by
  obtain ⟨B,row,g,hSub,hG,hOld,hRow⟩ := embed_dense_star_positions T S f hPart F.centre F.children
    positions F.apart hPositions (fun i _ hv => disjoint_left.mp F.fresh (F.within i hv))
    F.edge F.only hPlan π (fun i x hx => (hLayout i x hx).2) hLabel hColour
  have hHere (i) (v) (hv : v ∈ B i) : g v ∈ R ∧ g v+f (F.centre i) ∈ R.map π.toEmbedding := by
    let t := row i ⟨v,hv⟩
    have he : g v = t.val := hRow i ⟨v,hv⟩
    rw [he]
    obtain ⟨hr,hπ⟩ := hLayout i _ t.property
    exact ⟨hr,mem_map.mpr ⟨_,hr,hπ⟩⟩
  refine ⟨univ.biUnion B,g,?_,?_,hG,hOld,?_,?_⟩
  · intro v hv
    obtain ⟨i,_,hi⟩ := mem_biUnion.mp hv
    exact F.within i (hSub i hi)
  · rw [card_biUnion (fun i _ j _ hij => Disjoint.mono (hSub i) (hSub j) (F.apart _ _ hij))]
    exact sum_congr rfl (fun i _ => by simpa using Fintype.card_congr (row i))
  · apply dense_star_footprint T S f g hOld F.centre B _ _ _ hHere
    intro i v hv w hw
    exact F.only i v (hSub i hv) w (hw.imp id fun ⟨j,hj⟩ => ⟨j,hSub j hj⟩)
  · intro v hv
    obtain ⟨i,_,hi⟩ := mem_biUnion.mp hv
    exact (hHere i v hi).1

end StarField

end

end HarmoniousTrees.CompactDense
