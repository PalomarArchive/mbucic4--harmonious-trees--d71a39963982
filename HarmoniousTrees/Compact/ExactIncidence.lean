module

public import HarmoniousTrees.Compact.ExactLibraryPartition

@[expose] public section

/-! A row can mention symbols only at one cube vertex or at the ends of its cube edge. -/

open Finset
open scoped BigOperators Classical

namespace HarmoniousTrees.CompactDense

open CubeTransfers

noncomputable section

variable {d b n : ℕ}

def ExactSymbol.cubePoint : ExactSymbol d → Cube d
  | .input x => x
  | .digit _ x => x
  | .coordinate _ x => x

def exactRowCubeSites : ExactRelationRow d b (Fin 2) → Finset (Cube d)
  | .inl x => {x}
  | .inr (.inl x) => {x}
  | .inr (.inr (.inl (_,x))) => {x}
  | .inr (.inr (.inr (.inl (_,e)))) => {e.val.1,e.val.2}
  | .inr (.inr (.inr (.inr (_,e)))) => {e.val.1,e.val.2}

private theorem rowTerm_at_cube_site (a : Cube d → ZMod n) (w : Cube d → Fin 2 → ℤ)
    (row : ExactRelationRow d b (Fin 2)) (u : ExactSymbol d × ℤ) (hu : u ∈ exactRowTerms a w row) :
    u.1.cubePoint ∈ exactRowCubeSites row := by
  rcases row with x | x | ⟨j,x⟩ | ⟨k,e⟩ | ⟨j,e⟩
  · simp only [exactRowTerms,List.singleton_append,List.mem_cons,List.mem_append,List.mem_ofFn] at hu
    rcases hu with (rfl | ⟨j,h⟩) | ⟨k,h⟩
    · simp [ExactSymbol.cubePoint,exactRowCubeSites]
    · rw [← h]
      simp [ExactSymbol.cubePoint,exactRowCubeSites]
    · rw [← h]
      simp [ExactSymbol.cubePoint,exactRowCubeSites]
  · obtain ⟨j,h⟩ := List.mem_ofFn.mp hu
    rw [← h]
    simp [ExactSymbol.cubePoint,exactRowCubeSites]
  · simp only [exactRowTerms,List.mem_cons,List.not_mem_nil,or_false] at hu
    rcases hu with rfl | rfl <;> simp [ExactSymbol.cubePoint,exactRowCubeSites]
  · simp only [exactRowTerms,List.mem_cons,List.not_mem_nil,or_false] at hu
    rcases hu with rfl | rfl <;> simp [ExactSymbol.cubePoint,exactRowCubeSites]
  · simp only [exactRowTerms,List.mem_cons,List.not_mem_nil,or_false] at hu
    rcases hu with rfl | rfl <;> simp [ExactSymbol.cubePoint,exactRowCubeSites]

theorem occurrence_at_cube_site (a : Cube d → ZMod n) (w : Cube d → Fin 2 → ℤ)
    (o : RowOccurrence a w b) :
    (occurrenceTerm a w o).1.cubePoint ∈ exactRowCubeSites o.1.1 := by
  have h : occurrenceTerm a w o ∈ exactTokenTerms a w o.1 := List.get_mem _ _
  rw [exactTokenTerms,List.mem_map] at h
  obtain ⟨v,hv,hEq⟩ := h
  rw [signedTerms,List.mem_flatMap] at hv
  obtain ⟨u,hu,hMem⟩ := hv
  have hv' := List.eq_of_mem_replicate hMem
  have hSym : (occurrenceTerm a w o).1 = u.1 := (congrArg Prod.fst hEq).symm.trans (congrArg Prod.fst hv')
  rw [hSym]
  exact rowTerm_at_cube_site a w o.1.1 u hu

abbrev NeighbourEdge (d : ℕ) (x : Cube d) := Bool × neighbours d x

def orientNeighbour (x : Cube d) (e : NeighbourEdge d x) : CubeEdge d :=
  if e.1 then ⟨(x,e.2.val),(mem_neighbours _ _ _).mp e.2.property⟩
  else ⟨(e.2.val,x),(adj_symmetric _ _ _).mp ((mem_neighbours _ _ _).mp e.2.property)⟩

private theorem orientNeighbour_covers (x : Cube d) (e : CubeEdge d) (hx : x ∈ ({e.val.1,e.val.2} : Finset _)) :
    ∃ t : NeighbourEdge d x, orientNeighbour x t=e := by
  obtain ⟨⟨u,v⟩,hUV⟩ := e
  change x ∈ ({u,v} : Finset _) at hx
  rcases mem_insert.mp hx with rfl | hx
  · exact ⟨(true,⟨v,(mem_neighbours _ _ _).mpr hUV⟩),rfl⟩
  · obtain rfl := mem_singleton.mp hx
    exact ⟨(false,⟨u,(mem_neighbours _ _ _).mpr ((adj_symmetric _ _ _).mp hUV)⟩),rfl⟩

abbrev RowAtCube (d b : ℕ) (x : Cube d) :=
  Bool ⊕ Fin b ⊕ (Fin 2 × NeighbourEdge d x) ⊕ (Fin b × NeighbourEdge d x)

def rowAtCube (x : Cube d) : RowAtCube d b x → ExactRelationRow d b (Fin 2)
  | .inl true => .inl x
  | .inl false => .inr (.inl x)
  | .inr (.inl j) => .inr (.inr (.inl (j,x)))
  | .inr (.inr (.inl (k,e))) => .inr (.inr (.inr (.inl (k,orientNeighbour x e))))
  | .inr (.inr (.inr (j,e))) => .inr (.inr (.inr (.inr (j,orientNeighbour x e))))

def rowsTouching (x : Cube d) : Finset (ExactRelationRow d b (Fin 2)) :=
  (univ : Finset (RowAtCube d b x)).image (rowAtCube x)

theorem mem_rowsTouching_of_cube_site (x : Cube d) {row : ExactRelationRow d b (Fin 2)}
    (h : x ∈ exactRowCubeSites row) : row ∈ rowsTouching x := by
  unfold rowsTouching
  rcases row with u | u | ⟨j,u⟩ | ⟨k,e⟩ | ⟨j,e⟩
  · obtain rfl := mem_singleton.mp h
    exact mem_image.mpr ⟨.inl true,mem_univ _,rfl⟩
  · obtain rfl := mem_singleton.mp h
    exact mem_image.mpr ⟨.inl false,mem_univ _,rfl⟩
  · obtain rfl := mem_singleton.mp h
    exact mem_image.mpr ⟨.inr (.inl j),mem_univ _,rfl⟩
  · obtain ⟨u,rfl⟩ := orientNeighbour_covers x e h
    exact mem_image.mpr ⟨.inr (.inr (.inl (k,u))),mem_univ _,rfl⟩
  · obtain ⟨u,rfl⟩ := orientNeighbour_covers x e h
    exact mem_image.mpr ⟨.inr (.inr (.inr (j,u))),mem_univ _,rfl⟩

theorem rowsTouching_card (x : Cube d) : (rowsTouching (b := b) x).card ≤ (2+b)*(1+2*d) := by
  refine card_image_le.trans_eq ?_
  simp only [card_univ,RowAtCube,Fintype.card_sum,Fintype.card_bool,Fintype.card_fin,
    Fintype.card_prod,NeighbourEdge,Fintype.card_coe,card_neighbours]
  ring

theorem exactRowCapacity_le_eight (row : ExactRelationRow d b (Fin 2)) : exactRowCapacity row ≤ 8 := by
  rcases row with x | x | ⟨j,x⟩ | ⟨k,e⟩ | ⟨j,e⟩ <;> norm_num [exactRowCapacity]

theorem row_tokens_card_bound (S : Finset (ExactRelationRow d b (Fin 2))) :
    (S.sigma (fun row => (univ : Finset (Fin (exactRowCapacity row) × Bool)))).card ≤ 16*S.card := by
  rw [card_sigma]
  calc
    _ ≤ ∑ _ ∈ S, (16 : ℕ) := by
      apply sum_le_sum
      intro row _
      rw [card_univ,Fintype.card_prod,Fintype.card_fin,Fintype.card_bool]
      exact Nat.mul_le_mul_right _ (exactRowCapacity_le_eight row)
    _ = _ := by simp [Nat.mul_comm]

end

end HarmoniousTrees.CompactDense
