module

public import HarmoniousTrees.HallPaigeAssembly

@[expose] public section

open Finset
open scoped BigOperators

namespace HarmoniousTrees.HallPaige

open DenseExact

def ApproximateMatching {G : Type*} [DecidableEq G] [AddCommGroup G] (A : Triple G) (err : ℕ) : Prop :=
  ∃ M : Finset (Edge G), Matching M ∧ (∀ i, covered M i ⊆ A i) ∧
    tripleSize (fun i => A i \ covered M i) ≤ err

theorem ApproximateMatching.union {G : Type*} [DecidableEq G] [AddCommGroup G]
    {A B : Triple G} {a b : ℕ} (hA : ApproximateMatching A a) (hB : ApproximateMatching B b)
    (hDisj : ∀ i, Disjoint (A i) (B i)) : ApproximateMatching (fun i => A i ∪ B i) (a+b) := by
  obtain ⟨M, hM, hMS, hMC⟩ := hA
  obtain ⟨N, hN, hNS, hNC⟩ := hB
  refine ⟨M ∪ N, hM.union hN (fun i => (hDisj i).mono (hMS i) (hNS i)), ?_, ?_⟩
  · intro i
    rw [covered_union]
    exact Finset.union_subset_union (hMS i) (hNS i)
  · have hLeft (i : Fin 3) : ((A i ∪ B i) \ covered (M ∪ N) i).card ≤
        (A i \ covered M i).card + (B i \ covered N i).card := by
      apply (Finset.card_le_card ?_).trans (Finset.card_union_le _ _)
      intro x hx
      rw [covered_union, mem_sdiff, mem_union, mem_union] at hx
      rcases hx.1 with ha | hb
      · exact mem_union_left _ (mem_sdiff.2 ⟨ha, fun h => hx.2 (Or.inl h)⟩)
      · exact mem_union_right _ (mem_sdiff.2 ⟨hb, fun h => hx.2 (Or.inr h)⟩)
    refine (Finset.sum_le_sum fun i _ => hLeft i).trans ?_
    rw [sum_add_distrib]
    exact Nat.add_le_add hMC hNC

theorem ApproximateMatching.extra_vertices {G : Type*} [DecidableEq G] [AddCommGroup G]
    {A B : Triple G} {a b : ℕ} (hA : ApproximateMatching A a) (hB : tripleSize B ≤ b)
    (hDisj : ∀ i, Disjoint (A i) (B i)) : ApproximateMatching (fun i => A i ∪ B i) (a+b) := by
  apply hA.union _ hDisj
  exact ⟨∅, ⟨by simp, by simp [Set.InjOn]⟩, by simp [covered], by simpa [covered] using hB⟩

def approxLayout : Fin 3 → Fin 4 → Fin 4 :=
  ![![0,1,3,2], ![0,3,1,2], ![3,0,1,2]]

theorem approxLayout_injective (i : Fin 3) : Function.Injective (approxLayout i) := by
  fin_cases i <;> decide

def approxPieces {G : Type*} (blocks : Fin 4 → Triple G) (j : Fin 4) : Triple G :=
  fun i => blocks (approxLayout i j) i

private theorem approxPieces_cover {G : Type*} [DecidableEq G] (blocks : Fin 4 → Triple G) (i : Fin 3) :
    ((approxPieces blocks 0 i ∪ approxPieces blocks 1 i) ∪ approxPieces blocks 2 i) ∪ approxPieces blocks 3 i =
      ((blocks 0 i ∪ blocks 1 i) ∪ blocks 2 i) ∪ blocks 3 i := by
  fin_cases i
  · change ((blocks 0 _ ∪ blocks 1 _) ∪ blocks 3 _) ∪ blocks 2 _ = _
    ext x
    simp only [mem_union]
    tauto
  · change ((blocks 0 _ ∪ blocks 3 _) ∪ blocks 1 _) ∪ blocks 2 _ = _
    ext x
    simp only [mem_union]
    tauto
  · change ((blocks 3 _ ∪ blocks 0 _) ∪ blocks 1 _) ∪ blocks 2 _ = _
    ext x
    simp only [mem_union]
    tauto

/-- The three retained blocks and the external block are distributed into
the four tripartite instances in the proof of Lemma 3.9. -/
theorem four_way_approximate {G : Type*} [DecidableEq G] [AddCommGroup G]
    (blocks : Fin 4 → Triple G) (error : ℕ)
    (hDisj : ∀ i : Fin 3, Pairwise (fun a b : Fin 4 => Disjoint (blocks a i) (blocks b i)))
    (hPiece : ∀ j, ApproximateMatching (approxPieces blocks j) error) :
    ApproximateMatching (fun i => ((blocks 0 i ∪ blocks 1 i) ∪ blocks 2 i) ∪ blocks 3 i) (4*error) := by
  have hPair (i : Fin 3) : Pairwise (fun a b : Fin 4 => Disjoint (approxPieces blocks a i) (approxPieces blocks b i)) :=
    fun a b h => hDisj i (fun he => h ((approxLayout_injective i) he))
  have h01 := (hPiece 0).union (hPiece 1) (fun i => hPair i (by decide))
  have h012 := h01.union (hPiece 2) (fun i => Finset.disjoint_union_left.2
    ⟨hPair i (by decide), hPair i (by decide)⟩)
  have h0123 := h012.union (hPiece 3) (fun i => Finset.disjoint_union_left.2
    ⟨Finset.disjoint_union_left.2 ⟨hPair i (by decide), hPair i (by decide)⟩, hPair i (by decide)⟩)
  have hCover := funext (approxPieces_cover blocks)
  rw [hCover] at h0123
  convert h0123 using 1
  omega

end HarmoniousTrees.HallPaige
