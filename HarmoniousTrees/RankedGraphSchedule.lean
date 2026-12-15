module

public import HarmoniousTrees.RankedGraphStep

@[expose] public section

/-! Compose the graph extension over an ordered list of groups. -/

namespace HarmoniousTrees.RankedAffine

variable {V : Type*} [DecidableEq V] {G : SimpleGraph V} [Fintype G.edgeSet]

def stageVertices (prescribed : Finset V) (group : ℕ → Finset V) : ℕ → Finset V
  | 0 => prescribed
  | k + 1 => stageVertices prescribed group k ∪ group k

omit [Fintype G.edgeSet] in
theorem prescribed_subset_stageVertices (prescribed : Finset V) (group : ℕ → Finset V) (k : ℕ) :
    prescribed ⊆ stageVertices prescribed group k := by
  induction k with
  | zero => exact Finset.Subset.refl _
  | succ k ih => exact ih.trans Finset.subset_union_left

omit [Fintype G.edgeSet] in
theorem group_subset_stageVertices (prescribed : Finset V) (group : ℕ → Finset V)
    {j k : ℕ} (hj : j < k) : group j ⊆ stageVertices prescribed group k := by
  induction k with
  | zero => omega
  | succ k ih =>
    by_cases he : j = k
    · subst j
      exact Finset.subset_union_right
    · exact (ih (by omega)).trans Finset.subset_union_left

/-- Label all scheduled groups with the same rank-dependent coefficient.
The counts are the number of newly visible rows and colours, old or
forbidden values, and oriented extra tests at each stage. -/
theorem exists_ranked_labelling_of_schedule {g : V} {child : G.edgeSet → V} {prescribed : Finset V}
    {forbidden : Finset ℤ} (initial : RankedPartial g child prescribed prescribed forbidden)
    (hg : g ∈ prescribed) (hChild : ∀ e, child e ∈ e.val)
    (group : ℕ → Finset V) (rank : ℕ → ℕ) (sign : V → ℤ) (k : ℕ) (A : ℤ) (N B D F : ℕ)
    (hRank : ∀ j < k, 0 < rank j)
    (hDisj : ∀ j < k, Disjoint (stageVertices prescribed group j) (group j))
    (hIndep : ∀ j < k, ∀ v ∈ group j, ∀ w ∈ group j, ¬G.Adj v w)
    (hSign : ∀ j < k, ∀ v ∈ group j, sign v = 1 ∨ sign v = -1)
    (hSignInj : ∀ j < k, Set.InjOn sign (group j : Set V))
    (hN : ∀ j < k, (group j).card + (rankedEdges G g (stageVertices prescribed group (j + 1)) \
      rankedEdges G g (stageVertices prescribed group j)).card ≤ N)
    (hBlocked : ∀ j < k,
      (stageVertices prescribed group j).card + (rankedEdges G g (stageVertices prescribed group j)).card +
      forbidden.card ≤ B * rank j + D)
    (hF : ∀ j < k, 2 * (rankedEdges G g (stageVertices prescribed group (j + 1)) \
      rankedEdges G g (stageVertices prescribed group j)).card ≤ F) :
    ∃ (result : RankedPartial g child prescribed (stageVertices prescribed group k) forbidden),
      ∃ magnitude : ℕ → ℤ, (∀ v ∈ prescribed, result.label v = initial.label v) ∧
      ∀ j < k, magnitude j ∈ Set.Icc A (A + ((N * N + N * (B + D) + F) * rank j : ℕ)) ∧
        ∀ v ∈ group j, result.label v = sign v * magnitude j := by
  have go (n : ℕ) (hn : n ≤ k) :
      ∃ (result : RankedPartial g child prescribed (stageVertices prescribed group n) forbidden),
        ∃ magnitude : ℕ → ℤ, (∀ v ∈ prescribed, result.label v = initial.label v) ∧
        ∀ j < n, magnitude j ∈ Set.Icc A (A + ((N * N + N * (B + D) + F) * rank j : ℕ)) ∧
          ∀ v ∈ group j, result.label v = sign v * magnitude j := by
    induction n with
    | zero => exact ⟨initial, fun _ => A, fun _ _ => rfl, fun j hj => (Nat.not_lt_zero j hj).elim⟩
    | succ n ih =>
      have hn' : n < k := by omega
      obtain ⟨prior, magnitude, hInit, hPrior⟩ := ih (by omega)
      obtain ⟨a, next, ha, hKeep, hNew⟩ := prior.add_group
        (prescribed_subset_stageVertices prescribed group n hg) hChild (group n) (hDisj n hn')
        (hIndep n hn') sign (hSign n hn') (hSignInj n hn') A (hRank n hn')
        (hN n hn') (hBlocked n hn') (hF n hn')
      let mag := Function.update magnitude n a
      refine ⟨next, mag, fun v hv => (hKeep v (prescribed_subset_stageVertices prescribed group n hv)).trans
        (hInit v hv), ?_⟩
      intro j hj
      by_cases he : j = n
      · subst j
        simpa only [mag, Function.update_self] using And.intro ha hNew
      · have hj' : j < n := by omega
        obtain ⟨hjBound, hjLab⟩ := hPrior j hj'
        have hMag : mag j = magnitude j := Function.update_of_ne he _ _
        exact ⟨hMag.symm ▸ hjBound, fun v hv => (hKeep v (group_subset_stageVertices prescribed group hj' hv)).trans
          (by rw [hMag]; exact hjLab v hv)⟩
  exact go k le_rfl

end HarmoniousTrees.RankedAffine
