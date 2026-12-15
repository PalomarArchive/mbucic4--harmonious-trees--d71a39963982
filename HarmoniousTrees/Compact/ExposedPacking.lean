module

public import HarmoniousTrees.Compact.OrdinaryLayers

@[expose] public section

/-! Pack the exposed vertices into a bounded number of positions per
triple. Each parent belongs to the initial table or an earlier layer. -/

namespace HarmoniousTrees.Compact

variable {V : Type*} [Fintype V] [DecidableEq V]

structure ExposedPacking (parent : V → V) (fixed U : Finset V) (levels batches M : ℕ) where
  chunk : Fin levels × Fin batches → Finset V
  domain : ∀ j, chunk j ⊆ U
  complete : ∀ v ∈ U, ∃ j, v ∈ chunk j
  disjoint : Pairwise (fun a b => Disjoint (chunk a) (chunk b))
  size : ∀ j, (chunk j).card ≤ M
  before : ∀ j v, v ∈ chunk j → parent v ∈ fixed ∨
    ∃ i : Fin levels × Fin batches, i.1 < j.1 ∧ parent v ∈ chunk i

theorem exists_exposed_packing (parent : V → V) (fixed U : Finset V) {levels batches M : ℕ}
    (level : U → Fin levels)
    (hBefore : ∀ v : U, parent v.val ∈ fixed ∨ ∃ w : U, w.val = parent v.val ∧ level w < level v)
    (hSize : U.card ≤ batches*M) : Nonempty (ExposedPacking parent fixed U levels batches M) := by
  classical
  obtain ⟨e⟩ : Nonempty (U ↪ Fin batches × Fin M) :=
    Function.Embedding.nonempty_of_card_le (by simpa using hSize)
  let owner (v : U) := (level v,(e v).1)
  let chunk (j) := (U.attach.filter (fun v => owner v = j)).image Subtype.val
  have hMem (v : V) (j) : v ∈ chunk j ↔ ∃ w : U, owner w = j ∧ w.val = v := by
    simp [chunk]
  refine ⟨⟨chunk,?_,?_,?_,?_,?_⟩⟩
  · intro j v hv
    obtain ⟨w,_,rfl⟩ := (hMem v j).mp hv
    exact w.property
  · intro v hv
    exact ⟨_,(hMem v _).mpr ⟨⟨v,hv⟩,rfl,rfl⟩⟩
  · intro a b hab
    apply Finset.disjoint_left.mpr
    intro v ha hb
    obtain ⟨w,hwa,hv⟩ := (hMem v a).mp ha
    obtain ⟨u,hub,hu⟩ := (hMem v b).mp hb
    have hw : w = u := Subtype.ext (hv.trans hu.symm)
    exact hab (hwa.symm.trans ((congrArg owner hw).trans hub))
  · intro j
    let X := U.attach.filter (fun v => owner v = j)
    have hI : Set.InjOn (fun v => (e v).2) X := by
      intro v hv w hw he
      have h1 := congrArg Prod.snd ((Finset.mem_filter.mp hv).2.trans (Finset.mem_filter.mp hw).2.symm)
      exact e.injective (Prod.ext h1 he)
    apply Finset.card_image_le.trans
    have h := Finset.card_le_univ (X.image fun v => (e v).2)
    rw [Finset.card_image_of_injOn hI,Fintype.card_fin] at h
    exact h
  · intro j v hv
    obtain ⟨u,rfl,rfl⟩ := (hMem v j).mp hv
    rcases hBefore u with h|⟨w,he,hlt⟩
    · exact Or.inl h
    · exact Or.inr ⟨owner w,hlt,(hMem _ _).mpr ⟨w,rfl,he⟩⟩

theorem ParentDepth.exposed_packing (D : ParentDepth V)
    (ambient fixed starts trunk : Finset V) (hg : D.root ∈ trunk)
    (hTrunk : ∀ v ∈ trunk, v ∉ D.heldRegion fixed starts → v ∈ fixed)
    (hParent : ∀ v ∈ ambient, D.parent v ∈ ambient ∨ D.parent v ∈ fixed)
    {B batches M : ℕ} (hBound : ∀ v, D.layer hg v ≤ B+1)
    (hSize : (D.ordinaryRemaining ambient fixed starts).card ≤ batches*M) :
    Nonempty (ExposedPacking D.parent fixed (D.ordinaryRemaining ambient fixed starts) (B+1) batches M) := by
  refine exists_exposed_packing _ _ _ (D.ordinaryLevel hg hBound) ?_ hSize
  intro v
  rcases D.ordinaryRemaining_parent hg hTrunk hParent v.property with h|⟨h,hL⟩
  · exact Or.inl h
  · exact Or.inr ⟨⟨_,h⟩,rfl,D.ordinaryLevel_before hg hTrunk hBound (w := ⟨_,h⟩) (v := v) hL⟩

end HarmoniousTrees.Compact
