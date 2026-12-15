module

public import HarmoniousTrees.Compact.ExactChargeAssembly
public import HarmoniousTrees.Compact.ExactPerturbation

@[expose] public section

/-! Pack disjoint auxiliary pieces using a bound on the previously occupied sites. -/

open Finset
open scoped BigOperators Classical

namespace HarmoniousTrees.CompactDense

open DenseExact HallPaige

noncomputable section

variable {G J A : Type*} [AddCommGroup G] [DecidableEq G] [DecidableEq J]

private theorem unionSize_le (X Y : Triple G) :
    tripleSize (fun i => X i ∪ Y i) ≤ tripleSize X + tripleSize Y := by
  simp only [tripleSize,← sum_add_distrib]
  exact sum_le_sum (fun i _ => card_union_le _ _)

theorem pack_charged_pieces (indices : Finset J) (ambient forbidden : Triple G) (charges : J → A)
    (chargeOf : Triple G → A) (size : ℕ) (budget : ℕ)
    (hBudget : tripleSize forbidden + indices.card*size ≤ budget)
    (hPlace : ∀ j ∈ indices, ∀ F : Triple G, tripleSize F ≤ budget →
      ∃ P : Triple G, (∀ i, P i ⊆ ambient i \ F i) ∧ tripleSize P ≤ size ∧ chargeOf P=charges j) :
    ∃ piece : J → Triple G,
      (∀ j ∈ indices, ∀ i, piece j i ⊆ ambient i \ forbidden i) ∧
      (∀ i, Set.PairwiseDisjoint (indices : Set J) (fun j => piece j i)) ∧
      (∀ j ∈ indices, tripleSize (piece j) ≤ size ∧ chargeOf (piece j)=charges j) ∧
      tripleSize (tripleUnion indices piece) ≤ indices.card*size := by
  classical
  induction indices using Finset.induction_on with
  | empty =>
    exact ⟨fun _ _ => ∅,by simp,by simp [Set.PairwiseDisjoint,Set.Pairwise],by simp,by simp [tripleUnion,tripleSize]⟩
  | @insert j prev hj ih =>
    have hInc : prev.card*size+size = (insert j prev).card*size := by rw [card_insert_of_notMem hj,Nat.add_mul,one_mul]
    have hPrevBudget : tripleSize forbidden+prev.card*size ≤ budget := by omega
    obtain ⟨old,hOld,hSeparate,hLocal,hTotal⟩ := ih hPrevBudget
      (fun l hl => hPlace l (mem_insert_of_mem hl))
    let F : Triple G := fun i => forbidden i ∪ tripleUnion prev old i
    have hF : tripleSize F ≤ budget :=
      (unionSize_le _ _).trans ((Nat.add_le_add_left hTotal _).trans hPrevBudget)
    obtain ⟨P,hP,hPS,hPC⟩ := hPlace j (mem_insert_self _ _) F hF
    let piece := Function.update old j P
    have hAt : piece j = P := Function.update_self j P old
    have hPrev (l : J) (hl : l ∈ prev) : piece l = old l :=
      Function.update_of_ne (fun h : l=j => hj (h ▸ hl)) P old
    have hFresh (i : Fin 3) (l : J) (hl : l ∈ prev) : Disjoint (P i) (old l i) := by
      refine disjoint_left.mpr (fun x hx hx' => (mem_sdiff.mp (hP i hx)).2 ?_)
      exact mem_union_right _ (mem_biUnion.mpr ⟨l,hl,hx'⟩)
    refine ⟨piece,?_,?_,?_,?_⟩
    · intro l hl i
      rcases mem_insert.mp hl with rfl | hl
      · rw [hAt]
        intro x hx
        obtain ⟨ha,hf⟩ := mem_sdiff.mp (hP i hx)
        exact mem_sdiff.mpr ⟨ha,fun h => hf (mem_union_left _ h)⟩
      · rw [hPrev l hl]
        exact hOld l hl i
    · intro i l hl m hm hne
      change Disjoint (piece l i) (piece m i)
      rcases mem_insert.mp hl with hl' | hl' <;> rcases mem_insert.mp hm with hm' | hm'
      · exact (hne (hl'.trans hm'.symm)).elim
      · rw [hl',hAt,hPrev m hm']
        exact hFresh i m hm'
      · rw [hm',hAt,hPrev l hl']
        exact (hFresh i l hl').symm
      · rw [hPrev l hl',hPrev m hm']
        exact hSeparate i hl' hm' hne
    · intro l hl
      rcases mem_insert.mp hl with rfl | hl
      · rw [hAt]
        exact ⟨hPS,hPC⟩
      · rw [hPrev l hl]
        exact hLocal l hl
    · have hUnion : tripleUnion (insert j prev) piece = (fun i => P i ∪ tripleUnion prev old i) := by
        funext i
        rw [tripleUnion,biUnion_insert,hAt]
        congr 1
        exact biUnion_congr rfl (fun l hl => congrFun (hPrev l hl) i)
      rw [hUnion,← hInc]
      exact (unionSize_le _ _).trans (by omega)

end

end HarmoniousTrees.CompactDense
