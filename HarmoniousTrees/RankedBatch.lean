module

public import HarmoniousTrees.RankedAffine

@[expose] public section

/-! One group in a ranked labelling. Every new edge joins this group to an
earlier vertex, with either endpoint allowed to be the child. -/

namespace HarmoniousTrees.RankedAffine

variable {V E : Type*}

/-- The labels in one group have different signs. Fresh edge sums with the
same sign are distinguished by their old neighbour labels. -/
theorem exists_group_magnitude (A : ℤ) (newVertices : Finset V) (newEdges : Finset E) (blocked : Finset ℤ)
    (freshEnd oldEnd : E → V) (isFreshChild : E → Bool) (sign old : V → ℤ)
    (hFresh : ∀ e ∈ newEdges, freshEnd e ∈ newVertices)
    (hSign : ∀ v ∈ newVertices, sign v = 1 ∨ sign v = -1)
    (hSignInj : Set.InjOn sign (newVertices : Set V))
    (hOldNonzero : ∀ e ∈ newEdges, old (oldEnd e) ≠ 0)
    (hEndsInj : ∀ e ∈ newEdges, ∀ f ∈ newEdges,
      freshEnd e = freshEnd f → old (oldEnd e) = old (oldEnd f) → e = f)
    {i N B D F : ℕ} (hi : 0 < i)
    (hN : newVertices.card + newEdges.card ≤ N) (hBlocked : blocked.card ≤ B * i + D)
    (hF : 2 * newEdges.card ≤ F) :
    ∃ a ∈ Set.Icc A (A + ((N * N + N * (B + D) + F) * i : ℕ)),
      let row (v : V) := sign v * a
      let colour (e : E) := row (freshEnd e) + old (oldEnd e)
      let child (e : E) := if isFreshChild e then row (freshEnd e) else old (oldEnd e)
      Set.InjOn row (newVertices : Set V) ∧ Set.InjOn colour (newEdges : Set E) ∧
      (∀ v ∈ newVertices, ∀ e ∈ newEdges, row v ≠ colour e) ∧
      (∀ v ∈ newVertices, row v ∉ blocked) ∧
      (∀ e ∈ newEdges, colour e ∉ blocked ∧ child e + colour e ≠ 0 ∧ child e + 2 * colour e ≠ 0) := by
  classical
  let rowFn (v : V) : Affine := ⟨sign v, 0⟩
  let colourFn (e : E) : Affine := ⟨sign (freshEnd e), old (oldEnd e)⟩
  let childFn (e : E) : Affine := if isFreshChild e then rowFn (freshEnd e) else ⟨0, old (oldEnd e)⟩
  let test (p : E × ℤ) := (childFn p.1).childAndColour (colourFn p.1) p.2
  let new := newVertices.image rowFn ∪ newEdges.image colourFn
  let extra := (newEdges ×ˢ ({1, 2} : Finset ℤ)).image test
  have hNewCard : new.card ≤ N := by
    refine (Finset.card_union_le _ _).trans ?_
    exact (Nat.add_le_add Finset.card_image_le Finset.card_image_le).trans hN
  have hExtraCard : extra.card ≤ F := by
    have hc : ({1, 2} : Finset ℤ).card = 2 := by decide
    have he : ((newEdges ×ˢ ({1, 2} : Finset ℤ)).image test).card ≤
        (newEdges ×ˢ ({1, 2} : Finset ℤ)).card := Finset.card_image_le
    rw [Finset.card_product, hc, mul_comm] at he
    exact he.trans hF
  have hRow (v : V) (hv : v ∈ newVertices) : rowFn v ∈ new :=
    Finset.mem_union.mpr (Or.inl (Finset.mem_image_of_mem _ hv))
  have hCol (e : E) (he : e ∈ newEdges) : colourFn e ∈ new :=
    Finset.mem_union.mpr (Or.inr (Finset.mem_image_of_mem _ he))
  have hTest (e : E) (he : e ∈ newEdges) (j : ℤ) (hj : j ∈ ({1, 2} : Finset ℤ)) :
      test (e, j) ∈ extra := Finset.mem_image_of_mem _ (Finset.mem_product.mpr ⟨he, hj⟩)
  have hNonzero (f : Affine) (hf : f ∈ new) : f.slope ≠ 0 := by
    rcases Finset.mem_union.mp hf with hf | hf
    · obtain ⟨v, hv, rfl⟩ := Finset.mem_image.mp hf
      change sign v ≠ 0
      rcases hSign v hv with h | h <;> omega
    · obtain ⟨e, he, rfl⟩ := Finset.mem_image.mp hf
      change sign (freshEnd e) ≠ 0
      rcases hSign _ (hFresh e he) with h | h <;> omega
  have hExtra (f : Affine) (hf : f ∈ extra) : f.nonzero := by
    obtain ⟨⟨e, j⟩, he, rfl⟩ := Finset.mem_image.mp hf
    obtain ⟨he, hj⟩ := Finset.mem_product.mp he
    have hjPos : 0 < j := by
      rcases (show j = 1 ∨ j = 2 by simpa using hj) with rfl | rfl <;> decide
    apply Affine.childAndColour_nonzero (hSign _ (hFresh _ he)) ?_ hjPos
    cases hc : isFreshChild e <;> simp [childFn, rowFn, colourFn, hc]
  obtain ⟨a, ha, hInjective, hAvoid, hAvoidExtra⟩ := exists_batch_magnitude_of_rank A new blocked extra
    hi hNewCard hBlocked hExtraCard hNonzero hExtra
  have hEvalRow (v : V) : (rowFn v).eval a = sign v * a := by simp [rowFn, Affine.eval]
  have hEvalColour (e : E) : (colourFn e).eval a = sign (freshEnd e) * a + old (oldEnd e) := rfl
  have hEvalChild (e : E) : (childFn e).eval a =
      if isFreshChild e then sign (freshEnd e) * a else old (oldEnd e) := by
    cases h : isFreshChild e <;> simp [childFn, rowFn, Affine.eval, h]
  refine ⟨a, ha, ?_⟩
  dsimp only
  refine ⟨?_, ?_, ?_, ?_, ?_⟩
  · intro v hv w hw he
    apply hSignInj hv hw
    have hEq := hInjective _ (hRow v hv) _ (hRow w hw) (by simpa only [hEvalRow] using he)
    exact congrArg Affine.slope hEq
  · intro e he f hf h
    have hEq := hInjective _ (hCol e he) _ (hCol f hf) (by simpa only [hEvalColour] using h)
    apply hEndsInj e he f hf (hSignInj (hFresh e he) (hFresh f hf) (congrArg Affine.slope hEq))
    exact congrArg Affine.offset hEq
  · intro v hv e he h
    have hEq := hInjective _ (hRow v hv) _ (hCol e he) (by
      simpa only [hEvalRow, hEvalColour] using h)
    exact hOldNonzero e he (congrArg Affine.offset hEq).symm
  · intro v hv
    simpa only [hEvalRow] using hAvoid _ (hRow v hv)
  · intro e he
    have hKeep := hAvoid _ (hCol e he)
    have hTest' (j : ℤ) (hj : j ∈ ({1, 2} : Finset ℤ)) :
        (if isFreshChild e then sign (freshEnd e) * a else old (oldEnd e)) +
          j * (sign (freshEnd e) * a + old (oldEnd e)) ≠ 0 := by
      have h := hAvoidExtra _ (hTest e he j hj)
      simpa only [test, Affine.eval_childAndColour, hEvalChild, hEvalColour] using h
    exact ⟨by simpa only [hEvalColour] using hKeep,
      by simpa only [one_mul] using hTest' 1 (by simp),
      hTest' 2 (by simp)⟩

end HarmoniousTrees.RankedAffine
