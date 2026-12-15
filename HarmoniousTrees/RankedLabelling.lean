module

public import HarmoniousTrees.RankedGraphCounts

@[expose] public section

/-! The ranked labelling of a forest by singleton and nonadjacent pair batches. -/

namespace HarmoniousTrees.RankedAffine

variable {V W : Type*} [DecidableEq V] [DecidableEq W] [Fintype V]
  {G : SimpleGraph V} [Fintype G.edgeSet]

private theorem mem_stageVertices {V : Type*} [DecidableEq V]
    (P : Finset V) (batch : ℕ → Finset V) (j : ℕ) (v : V) :
    v ∈ stageVertices P batch j ↔ v ∈ P ∨ ∃ i < j, v ∈ batch i := by
  induction j with
  | zero => simp [stageVertices]
  | succ j ih =>
    rw [stageVertices, Finset.mem_union, ih]
    constructor
    · rintro ((h | ⟨i, hi, hv⟩) | hv)
      · exact Or.inl h
      · exact Or.inr ⟨i, by omega, hv⟩
      · exact Or.inr ⟨j, by omega, hv⟩
    · rintro (h | ⟨i, hi, hv⟩)
      · exact Or.inl (Or.inl h)
      · by_cases he : i = j
        · exact Or.inr (he ▸ hv)
        · exact Or.inl (Or.inr ⟨i, by omega, hv⟩)

private theorem card_group {V W : Type*} [Fintype V] [DecidableEq W]
    (group : V → W) (w : W) : (Finset.univ.filter fun v => group v = w).card =
      Nat.card {v // group v = w} := by
  rw [← Set.ncard_coe_finset]
  have hSet : (↑(Finset.univ.filter fun v => group v = w) : Set V) = {v | group v = w} := by
    ext v
    simp
  rw [hSet]
  rfl

omit [Fintype V] in
private theorem cast_labelling_label {g : V} {child : G.edgeSet → V}
    {prescribed used used' : Finset V} {forbidden : Finset ℤ}
    (h : used = used') (result : RankedPartial g child prescribed used forbidden) :
    (h ▸ result : RankedPartial g child prescribed used' forbidden).label = result.label := by
  cases h
  rfl

def vertexBatches (group : V → W) (active : Finset W) (prescribed : Finset V) : Finset V :=
  prescribed ∪ Finset.univ.filter (fun v => group v ∈ active)

/-- Lemma `ranked`: earlier neighbours of each new group stay bounded in
number, and there are at most twice as many earlier groups as its rank. The
labels retain the initial prescribed values, and the bound depends only on
the numbers of prescribed and forbidden values. -/
theorem exists_ranked_forest_labelling {g : V} {child : G.edgeSet → V}
    {prescribed : Finset V} {forbidden : Finset ℤ}
    (initial : RankedPartial g child prescribed prescribed forbidden)
    (hG : G.IsAcyclic) (hg : g ∈ prescribed) (hChild : ∀ e, child e ∈ e.val)
    (group : V → W) (active : Finset W)
    (hFiber : ∀ w : W, Nat.card {v // group v = w} ≤ 2)
    (hIndependent : ∀ ⦃v w⦄, G.Adj v w → group v ≠ group w)
    (hPrescribed : ∀ v ∈ prescribed, group v ∉ active)
    (rank : W → ℕ) (hRank : Function.Injective rank) (hRankPos : ∀ w, 0 < rank w)
    (sign : V → ℤ) (hSign : ∀ v, group v ∈ active → sign v = 1 ∨ sign v = -1)
    (hSignInj : ∀ w ∈ active, Set.InjOn sign {v | group v = w}) (A : ℤ) :
    let edgeBound := 8 + 2 * prescribed.card
    let B := 8
    let D := 2 * prescribed.card + forbidden.card
    let N := 2 + edgeBound
    let C := N * N + N * (B + D) + 2 * edgeBound
    ∃ (result : RankedPartial g child prescribed (vertexBatches group active prescribed) forbidden)
      (magnitude : W → ℤ), (∀ v ∈ prescribed, result.label v = initial.label v) ∧
      (∀ w ∈ active, magnitude w ∈ Set.Icc A (A + ((C * rank w : ℕ) : ℤ))) ∧
      ∀ v, group v ∈ active → result.label v = sign v * magnitude (group v) := by
  classical
  obtain ⟨order, hNodup, hOrderMem, hOrder⟩ :=
    RankedForest.exists_group_order hG group hFiber hIndependent rank hRank hRankPos active
  let batch (j : ℕ) : Finset V :=
    if hj : j < order.length then Finset.univ.filter (fun v => group v = order[j]) else ∅
  let batchRank (j : ℕ) : ℕ := if hj : j < order.length then rank order[j] else 0
  have hMem (j : ℕ) (hj : j < order.length) (v : V) : v ∈ batch j ↔ group v = order[j] := by
    simp [batch, hj]
  have hRk (j : ℕ) (hj : j < order.length) : batchRank j = rank order[j] := by
    simp [batchRank, hj]
  have hActive (j : ℕ) (hj : j < order.length) : order[j] ∈ active :=
    (hOrderMem _).mp (List.getElem_mem hj)
  have hPos (j : ℕ) (hj : j < order.length) : j + 1 ≤ 2 * batchRank j := by
    rw [hRk j hj]
    have h := (hOrder order[j] (List.getElem_mem hj)).1
    simpa only [hNodup.idxOf_getElem j hj] using h
  have hPrevious {j : ℕ} (hj : j ≤ order.length) {v : V}
      (hv : v ∈ stageVertices prescribed batch j) (hp : v ∉ prescribed) :
      group v ∈ (order.take j).toFinset := by
    obtain ⟨i, hi, hvi⟩ := ((mem_stageVertices prescribed batch j v).mp hv).resolve_left hp
    have hi' : i < order.length := lt_of_lt_of_le hi hj
    have he := (hMem i hi' v).mp hvi
    rw [he]
    apply List.mem_toFinset.mpr
    refine (List.mem_take_iff_idxOf_lt (List.getElem_mem hi')).mpr ?_
    rwa [hNodup.idxOf_getElem i hi']
  have hCard (j : ℕ) (hj : j < order.length) : (batch j).card ≤ 2 := by
    simpa [batch, hj, card_group] using hFiber order[j]
  have hDisj (j : ℕ) (hj : j < order.length) : Disjoint (stageVertices prescribed batch j) (batch j) := by
    apply Finset.disjoint_left.mpr
    intro v hv hbatch
    have hvw := (hMem j hj v).mp hbatch
    have hPres : v ∉ prescribed := fun hp => hPrescribed v hp (hvw ▸ hActive j hj)
    have hh := List.mem_toFinset.mp (hPrevious (Nat.le_of_lt hj) hv hPres)
    rw [hvw] at hh
    have hh' := (List.mem_take_iff_idxOf_lt (List.getElem_mem hj)).mp hh
    rw [hNodup.idxOf_getElem j hj] at hh'
    exact (Nat.lt_irrefl _ hh')
  have hDegree (j : ℕ) (hj : j < order.length) :
      RankedOrder.degree (RankedForest.leftGroup (G := G) group) (RankedForest.rightGroup (G := G) group)
        (order.take (j + 1)).toFinset order[j] ≤ 8 := by
    have hh := (hOrder order[j] (List.getElem_mem hj)).2
    simpa only [hNodup.idxOf_getElem j hj] using hh
  let edgeBound := 8 + 2 * prescribed.card
  have hNewEdge (j : ℕ) (hj : j < order.length) :
      (rankedEdges G g (stageVertices prescribed batch (j + 1)) \
        rankedEdges G g (stageVertices prescribed batch j)).card ≤ edgeBound := by
    have hBound := card_new_rankedEdges_le (G := G) g (stageVertices prescribed batch j) (batch j)
      prescribed group ((order.take (j + 1)).toFinset) order[j]
      (prescribed_subset_stageVertices _ _ _) (hDisj j hj) (fun v h => (hMem j hj v).mp h)
      (fun v h hv => hPrevious (j := j + 1) hj h hv) (hDegree j hj)
    apply hBound.trans
    exact Nat.add_le_add_left (Nat.mul_le_mul_right _ (hCard j hj)) _
  have hBlocked (j : ℕ) (hj : j < order.length) :
      (stageVertices prescribed batch j).card + (rankedEdges G g (stageVertices prescribed batch j)).card +
        forbidden.card ≤ 8 * batchRank j + (2 * prescribed.card + forbidden.card) := by
    have hSeen := stageVertices_card_le prescribed batch hCard j (by omega)
    have hEdges := card_rankedEdges_le hG g (stageVertices prescribed batch j)
    have hIdx := hPos j hj
    omega
  obtain ⟨result, mag, hFixed, hLabels⟩ := exists_ranked_labelling_of_schedule initial hg hChild
    batch batchRank sign order.length A (2 + edgeBound) 8 (2 * prescribed.card + forbidden.card) (2 * edgeBound)
    (fun j hj => (hRk j hj).symm ▸ hRankPos _) hDisj
    (fun j hj v hv u hu ha => hIndependent ha (((hMem j hj v).mp hv).trans ((hMem j hj u).mp hu).symm))
    (fun j hj v hv => hSign v (((hMem j hj v).mp hv).symm ▸ hActive j hj))
    (fun j hj v hv u hu he => hSignInj order[j] (hActive j hj)
      ((hMem j hj v).mp hv) ((hMem j hj u).mp hu) he)
    (fun j hj => Nat.add_le_add (hCard j hj) (hNewEdge j hj)) hBlocked
    (fun j hj => Nat.mul_le_mul_left 2 (hNewEdge j hj))
  have hTarget : stageVertices prescribed batch order.length = vertexBatches group active prescribed := by
    ext v
    simp only [mem_stageVertices, vertexBatches, Finset.mem_union, Finset.mem_filter,
      Finset.mem_univ, true_and]
    apply or_congr_right
    constructor
    · rintro ⟨j, hj, hv⟩
      rw [(hMem j hj v).mp hv]
      exact hActive j hj
    · intro hv
      obtain ⟨j, hj, he⟩ := List.mem_iff_getElem.mp ((hOrderMem _).mpr hv)
      exact ⟨j, hj, (hMem j hj v).mpr he.symm⟩
  let output : RankedPartial g child prescribed (vertexBatches group active prescribed) forbidden :=
    hTarget ▸ result
  have hOutput : output.label = result.label := cast_labelling_label hTarget result
  refine ⟨output, fun w => mag (order.idxOf w), ?_, ?_, ?_⟩
  · simpa only [hOutput] using hFixed
  · intro w hw
    obtain ⟨j, hj, rfl⟩ := List.mem_iff_getElem.mp ((hOrderMem _).mpr hw)
    change mag (order.idxOf order[j]) ∈ Set.Icc _ _
    rw [hNodup.idxOf_getElem j hj]
    simpa only [hRk j hj] using (hLabels j hj).1
  · intro v hv
    obtain ⟨j, hj, he⟩ := List.mem_iff_getElem.mp ((hOrderMem _).mpr hv)
    rw [hOutput]
    change result.label v = sign v * mag (order.idxOf (group v))
    rw [← he, hNodup.idxOf_getElem j hj]
    exact (hLabels j hj).2 v ((hMem j hj v).mpr he.symm)

end HarmoniousTrees.RankedAffine
