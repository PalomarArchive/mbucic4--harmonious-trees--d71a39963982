module

public import HarmoniousTrees.DenseMatching

@[expose] public section

/-! The appendix's cyclic block with two explicit sum matchings. -/

open Finset

namespace HarmoniousTrees.CompactDense

open DenseExact

variable {G I : Type*} [AddCommGroup G] [DecidableEq G] [Fintype I]

noncomputable section

def coordinateImages {J : Type*} [Fintype J] (f : Fin 3 → J → G) : Triple G :=
  fun i => univ.image (f i)

private def coordinateEquiv {J : Type*} [Fintype J] (f : J → G) (hf : Function.Injective f) :
    J ≃ ((univ : Finset J).image f) :=
  Equiv.ofBijective (fun x => ⟨f x, mem_image_of_mem f (mem_univ x)⟩) (by
    constructor
    · intro x y h
      exact hf (congrArg Subtype.val h)
    · intro y
      obtain ⟨x, _, hx⟩ := mem_image.1 y.property
      exact ⟨x, Subtype.ext hx⟩)

theorem perfectSumMatching_of_coordinateImages {J : Type*} [Fintype J] (f : Fin 3 → J → G)
    (hInj : ∀ i, Function.Injective (f i)) (hSum : ∀ q, f 0 q + f 1 q = f 2 q) :
    PerfectSumMatching (coordinateImages f) := by
  let E (i : Fin 3) := coordinateEquiv (f i) (hInj i)
  refine ⟨(E 0).symm.trans (E 1), (E 0).symm.trans (E 2), fun x => ?_⟩
  have hx : f 0 ((E 0).symm x) = (x : G) := congrArg Subtype.val ((E 0).apply_symm_apply x)
  change (x : G) + f 1 ((E 0).symm x) = f 2 ((E 0).symm x)
  rw [← hx]
  exact hSum _

/-- The six new labels per index, with the cyclic phase recurrence imposed. -/
structure BlockPlan (I G : Type*) [AddCommGroup G] where
  input : Fin 3 → I → G
  previous : Equiv.Perm I
  phase : I → G
  slot : I → G
  phase_difference : ∀ j, phase j - phase (previous j) = input 0 j + input 1 j - input 2 j

def BlockPlan.x (P : BlockPlan I G) (j : I) : G := P.slot (P.previous j) - P.input 1 j
def BlockPlan.y (P : BlockPlan I G) (j : I) : G := P.slot j - P.x j
def BlockPlan.X (P : BlockPlan I G) (j : I) : G := P.x j + P.phase j
def BlockPlan.Y (P : BlockPlan I G) (j : I) : G := P.input 2 j - P.X (P.previous j)
def BlockPlan.Z (P : BlockPlan I G) (j : I) : G := P.input 0 j + P.y (P.previous j)

def BlockPlan.fresh (P : BlockPlan I G) (i : Fin 3) (q : Fin 2 × I) : G :=
  ![![P.x, P.X], ![P.y, P.Y], ![P.slot, P.Z]] i q.1 q.2

theorem BlockPlan.first_row_sum (P : BlockPlan I G) (j : I) : P.x j + P.y j = P.slot j := by
  simp [BlockPlan.y]

theorem BlockPlan.second_row_sum (P : BlockPlan I G) (j : I) : P.X j + P.Y j = P.Z j := by
  calc
    _ = P.x j - P.x (P.previous j) + (P.phase j - P.phase (P.previous j)) + P.input 2 j := by
      simp only [BlockPlan.Y, BlockPlan.X]
      abel
    _ = _ := by
      rw [P.phase_difference]
      simp only [BlockPlan.Z, BlockPlan.y, BlockPlan.x]
      abel

private def splitRows (I : Type*) : (Fin 3 × I) ≃ (I ⊕ (Fin 2 × I)) where
  toFun q := ![fun x => Sum.inl x, fun x => Sum.inr (0,x), fun x => Sum.inr (1,x)] q.1 q.2
  invFun r := r.elim (fun x => (0,x)) (fun q => (q.1.succ,q.2))
  left_inv q := by rcases q with ⟨i,x⟩; fin_cases i <;> rfl
  right_inv q := by
    rcases q with x | ⟨i,x⟩
    · rfl
    · fin_cases i <;> rfl

private def rearrange (π : Equiv.Perm (Fin 3)) (advance : Fin 3 → Equiv.Perm I) : Equiv.Perm (Fin 3 × I) where
  toFun q := (π q.1, advance q.1 q.2)
  invFun q := (π.symm q.1, (advance (π.symm q.1)).symm q.2)
  left_inv q := by simp
  right_inv q := by simp

private def rowPlace (i : Fin 3) : Equiv.Perm (Fin 3) :=
  ![Equiv.addRight (1 : Fin 3), Equiv.swap 1 2, Equiv.swap 0 1] i

private def BlockPlan.wholeIndex (P : BlockPlan I G) (i : Fin 3) : (Fin 3 × I) ≃ (I ⊕ (Fin 2 × I)) :=
  (rearrange (rowPlace i) (fun r => if r = i+1 then P.previous else Equiv.refl I)).trans (splitRows I)

private def BlockPlan.whole (P : BlockPlan I G) (i : Fin 3) (q : Fin 3 × I) : G :=
  Sum.elim (P.input i) (P.fresh i) (P.wholeIndex i q)

private theorem BlockPlan.whole_sums (P : BlockPlan I G) (q : Fin 3 × I) :
    P.whole 0 q + P.whole 1 q = P.whole 2 q := by
  rcases q with ⟨i,j⟩
  fin_cases i
  · change P.x j + P.input 1 j = P.slot (P.previous j)
    simp [BlockPlan.x]
  · change P.X (P.previous j) + P.Y j = P.input 2 j
    simp [BlockPlan.Y]
  · change P.input 0 j + P.y (P.previous j) = P.Z j
    rfl

private theorem BlockPlan.whole_images (P : BlockPlan I G) : coordinateImages P.whole =
    (fun i => coordinateImages P.fresh i ∪ coordinateImages P.input i) := by
  funext i
  ext x
  constructor
  · intro hx
    obtain ⟨r,_,rfl⟩ := mem_image.1 hx
    unfold BlockPlan.whole
    cases h : P.wholeIndex i r with
    | inl u => exact mem_union_right _ (mem_image.2 ⟨u,mem_univ _,rfl⟩)
    | inr v => exact mem_union_left _ (mem_image.2 ⟨v,mem_univ _,rfl⟩)
  · intro hx
    rcases mem_union.1 hx with hy | hy
    · obtain ⟨a,_,rfl⟩ := mem_image.1 hy
      obtain ⟨r,hr⟩ := (P.wholeIndex i).surjective (Sum.inr a)
      exact mem_image.2 ⟨r,mem_univ _,by simp [BlockPlan.whole,hr]⟩
    · obtain ⟨a,_,rfl⟩ := mem_image.1 hy
      obtain ⟨r,hr⟩ := (P.wholeIndex i).surjective (Sum.inl a)
      exact mem_image.2 ⟨r,mem_univ _,by simp [BlockPlan.whole,hr]⟩

/-- The same fresh labels can be matched either alone or together with the input
block. The only placement assumptions are injectivity and freshness in each part. -/
theorem BlockPlan.two_matchings (P : BlockPlan I G)
    (hInput : ∀ i, Function.Injective (P.input i)) (hFresh : ∀ i, Function.Injective (P.fresh i))
    (hAway : ∀ i, Disjoint (coordinateImages P.fresh i) (coordinateImages P.input i)) :
    PerfectSumMatching (coordinateImages P.fresh) ∧
      PerfectSumMatching (fun i => coordinateImages P.fresh i ∪ coordinateImages P.input i) := by
  refine ⟨perfectSumMatching_of_coordinateImages P.fresh hFresh ?_, ?_⟩
  · rintro ⟨i,j⟩
    fin_cases i
    · exact P.first_row_sum j
    · exact P.second_row_sum j
  · rw [← P.whole_images]
    apply perfectSumMatching_of_coordinateImages P.whole _ P.whole_sums
    intro i
    apply Function.Injective.comp _ (P.wholeIndex i).injective
    intro a b h
    cases a with
    | inl a =>
      cases b with
      | inl b => exact congrArg Sum.inl (hInput i h)
      | inr b => exact (Finset.disjoint_left.1 (hAway i) (mem_image_of_mem _ (mem_univ b))
          (mem_image.2 ⟨a,mem_univ _,h⟩)).elim
    | inr a =>
      cases b with
      | inl b => exact (Finset.disjoint_left.1 (hAway i) (mem_image_of_mem _ (mem_univ a))
          (mem_image.2 ⟨b,mem_univ _,h.symm⟩)).elim
      | inr b => exact congrArg Sum.inr (hFresh i h)

end

end HarmoniousTrees.CompactDense
