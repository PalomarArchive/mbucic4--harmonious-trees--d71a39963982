module

public import HarmoniousTrees.Compact.ExactPlaceAuxiliary
public import HarmoniousTrees.Compact.ExactConcreteBlock
public import HarmoniousTrees.Compact.ExactBalancedBlocks
public import HarmoniousTrees.Compact.ExactBlockCounting
public import HarmoniousTrees.Compact.ExactPacking

@[expose] public section

/-! Build one small absorber for all balanced subsets of a prescribed reserve. -/

open Finset
open scoped BigOperators Classical

namespace HarmoniousTrees.CompactDense

open DenseExact HallPaige

noncomputable section

variable {n b : ℕ} [NeZero n] {R : Triple (ZMod n)}

private theorem auxiliary_copy_coordinate_bound (L : ReserveRelationLibrary R)
    (u : L.Occurrence b × Bool) (hu : u ∈ L.occurrences b ×ˢ (univ : Finset Bool)) :
    |(L.copyCharge u).2.1| ≤ 1 ∧ |(L.copyCharge u).2.2| ≤ 1 := by
  obtain ⟨o,s⟩ := u
  have hO := (mem_product.mp hu).1
  have hAux := (mem_filter.mp hO).2
  generalize hName : (occurrenceTerm L.label L.coordinate o).1 = name
  change (occurrenceTerm L.label L.coordinate o).1.IsAuxiliary at hAux
  rw [hName] at hAux
  unfold ReserveRelationLibrary.copyCharge
  change |(signedCharge s (L.symbolCharge (occurrenceTerm L.label L.coordinate o).1)).2.1| ≤ 1 ∧
    |(signedCharge s (L.symbolCharge (occurrenceTerm L.label L.coordinate o).1)).2.2| ≤ 1
  rw [hName]
  cases name with
  | input x => exact hAux.elim
  | digit j x => cases s <;> norm_num [signedCharge,ReserveRelationLibrary.symbolCharge,
      ExactSymbol.expandedCharge,expandedToCharge,digitSymbol]
  | coordinate k x =>
    cases s <;> fin_cases k <;> norm_num [signedCharge,ReserveRelationLibrary.symbolCharge,
      ExactSymbol.expandedCharge,expandedToCharge,integerSymbol]

def reserveInitialForbidden (A raw R : Triple (ZMod n)) : Triple (ZMod n) :=
  fun i => R i ∪ (raw i \ A i)

def reserveBlockSizeBound (b : ℕ) : ℕ := 16*(b+3)+3

def reserveLibraryCost (L : ReserveRelationLibrary R) (b : ℕ) : ℕ :=
  8*(L.occurrences b ×ˢ (univ : Finset Bool)).card + (L.allBlocks b).card*(6*reserveBlockSizeBound b)

theorem build_reserve_absorber (A raw R : Triple (ZMod n)) (hR : ∀ i, R i ⊆ A i)
    (hRNonempty : 0 < (taggedVertices R).card) (hb : n < 2^b)
    (hZero0 : 0 ∉ A 0) (hZero1 : 0 ∉ A 1)
    (shifts : Fin 3 → Fin 3 → Finset (ZMod n)) (D budget : ℕ)
    (hZeroShift : ∀ i j, 0 ∈ shifts i j) (hShift : ∀ i j, shifts i j ⊆ blockPartShifts n i j)
    (hShiftD : ∀ i j, (shifts i j).card ≤ D) (hLarge : 8*reserveBlockSizeBound b < n)
    (hBudget : ∀ L : ReserveRelationLibrary R,
      tripleSize (reserveInitialForbidden A raw R)+reserveLibraryCost L b ≤ budget)
    (hSupply : ∀ M : SignedMenu n, signedMenuCompatible M shifts →
      ∃ choices : Finset (ZMod n),
        10*budget+2*((6*reserveBlockSizeBound b)^2*D) < choices.card ∧
        ∀ z ∈ choices, ∀ i ∈ signedMenuActive M, signedMenuValue M i z ∈ (flipThird raw) (signedMenuPart M i)) :
    ∃ Abs : Triple (ZMod n), (∀ i, Abs i ⊆ A i \ R i) ∧ tripleSize Abs ≤ budget ∧
      ∀ S : Triple (ZMod n), BalancedZero S → (∀ i, S i ⊆ R i) →
        PerfectZeroSumMatching (fun i => Abs i ∪ S i) := by
  classical
  obtain ⟨L,hL⟩ := partitioned_reserve_physical_blocks R hRNonempty hb
  let I := L.occurrences b ×ˢ (univ : Finset Bool)
  let F := reserveInitialForbidden A raw R
  let K := reserveBlockSizeBound b
  let all := L.allBlocks b
  let cost (_ : L.BlockIndex b) := 6*K
  have hCostSum : (∑ j ∈ all, cost j) = all.card*(6*K) := by simp only [cost,sum_const]; rfl
  have hBudget' : tripleSize F+8*I.card+all.card*(6*K) ≤ budget := by
    have hh := hBudget L
    change tripleSize F+(8*I.card+all.card*(6*K)) ≤ budget at hh
    omega
  have hPack (u : L.Occurrence b × Bool) (hu : u ∈ I) (forbidden : Triple (ZMod n))
      (hForbid : tripleSize forbidden ≤ budget) :
      ∃ P : Triple (ZMod n), (∀ i, P i ⊆ raw i \ forbidden i) ∧ tripleSize P ≤ 8 ∧ blockCharge P=L.copyCharge u := by
    let avoid := (univ : Finset (Fin 3)).biUnion (flipThird forbidden)
    have hAvoid : avoid.card ≤ budget := (card_biUnion_le.trans_eq (flipThird_size forbidden)).trans hForbid
    generalize he : L.copyCharge u = c
    obtain ⟨z,x,y⟩ := c
    obtain ⟨hX,hY⟩ := auxiliary_copy_coordinate_bound L u hu
    rw [he] at hX hY
    change |x| ≤ 1 at hX
    change |y| ≤ 1 at hY
    have hAuxSupply (M : SignedMenu n) (hM : signedMenuCompatible M shifts) :
        ∃ choices : Finset (ZMod n), 10*avoid.card+2*(requestConflicts
          (univ : Finset (AuxRequest (2+x).toNat (2+y).toNat)) auxPart shifts).card < choices.card ∧
        ∀ z ∈ choices, ∀ i ∈ signedMenuActive M, signedMenuValue M i z ∈ flipThird raw (signedMenuPart M i) := by
      obtain ⟨choices,hCount,hGood⟩ := hSupply M hM
      have hx := abs_le.mp hX
      have hy := abs_le.mp hY
      have hSmall : (univ : Finset (AuxRequest (2+x).toNat (2+y).toNat)).card ≤ 8 := by
        simp only [card_univ,AuxRequest,AuxFree,Fintype.card_sum,Fintype.card_fin,Fintype.card_unit]
        omega
      have hPairs := request_conflicts_card_le (univ : Finset (AuxRequest (2+x).toNat (2+y).toNat)) auxPart shifts D hShiftD
      have hM : 8 ≤ 6*K := by dsimp only [K,reserveBlockSizeBound]; omega
      have hPairCount := hPairs.trans (Nat.mul_le_mul_right D (Nat.pow_le_pow_left (hSmall.trans hM) 2))
      exact ⟨choices,(Nat.add_le_add (Nat.mul_le_mul_left 10 hAvoid) (Nat.mul_le_mul_left 2 hPairCount)).trans_lt hCount,hGood⟩
    obtain ⟨P,hP,hSub,hCount⟩ := exists_auxiliary_charge_from_signed_catalogue (flipThird raw) avoid shifts
      hZeroShift z x y hX hY hAuxSupply
    have hSub' (i : Fin 3) : P i ⊆ flipThird raw i \ flipThird forbidden i := by
      intro g hg
      obtain ⟨hA,hF⟩ := mem_sdiff.mp (hSub i hg)
      exact mem_sdiff.mpr ⟨hA,fun h => hF (mem_biUnion.mpr ⟨i,mem_univ _,h⟩)⟩
    refine ⟨flipThird P,fun i => ?_,(flipThird_size P).trans_le hCount,hP⟩
    have hh := flipThird_mono hSub' i
    rwa [flipThird_sdiff,flipThird_involutive,flipThird_involutive] at hh
  obtain ⟨pieces,hPlaced,hDisjoint,hSmall,hSize⟩ := pack_charged_pieces I raw F L.copyCharge blockCharge 8 budget
    (by omega) hPack
  let Aux := tripleUnion I pieces
  let occupied : Triple (ZMod n) := fun i => F i ∪ Aux i
  let block := L.physicalBlock b pieces
  let ambient : Triple (ZMod n) := fun i => A i ∩ raw i
  have hNew (i : Fin 3) : Aux i ⊆ ambient i \ R i := by
    intro x hx
    obtain ⟨u,hu,hx⟩ := mem_biUnion.mp hx
    obtain ⟨hRaw,hNo⟩ := mem_sdiff.mp (hPlaced u hu i hx)
    have hIn : x ∈ A i := by
      by_contra hn
      exact hNo (mem_union_right _ (mem_sdiff.mpr ⟨hRaw,hn⟩))
    exact mem_sdiff.mpr ⟨mem_inter.mpr ⟨hIn,hRaw⟩,fun h => hNo (mem_union_left _ h)⟩
  have hAway (i : Fin 3) : Disjoint (Aux i) (R i) :=
    disjoint_left.mpr (fun x hx hR => (mem_sdiff.mp (hNew i hx)).2 hR)
  have hPhysical (j : L.BlockIndex b) (i : Fin 3) : block j i ⊆ Aux i ∪ R i :=
    L.physicalBlock_subset b pieces j i
  have hBlockF (j : L.BlockIndex b) (i : Fin 3) : block j i ⊆ occupied i := by
    intro x hx
    rcases mem_union.mp (hPhysical j i hx) with h | h
    · exact mem_union_right _ h
    · exact mem_union_left _ (mem_union_left _ h)
  have hBal := physical_reserve_blocks_balanced L hb pieces hDisjoint hAway (fun u hu => (hSmall u hu).2)
  have hBound (j : L.BlockIndex b) : tripleSize (block j) ≤ K :=
    L.physicalBlock_size_le b pieces (fun u hu => (hSmall u hu).1) j
  have hP (j : L.BlockIndex b) (hj : j ∈ all) (G : Triple (ZMod n))
      (hGF : ∀ i, occupied i ⊆ G i) (hG : tripleSize G ≤ budget) :
      ∃ E : Triple (ZMod n), (∀ i, E i ⊆ ambient i \ G i) ∧ tripleSize E ≤ cost j ∧
        PerfectZeroSumMatching E ∧ PerfectZeroSumMatching (fun i => E i ∪ block j i) := by
    have hPart (i : Fin 3) : ((block j i).card) ≤ K := by
      exact (single_le_sum (f := fun i => (block j i).card) (fun _ _ => Nat.zero_le _) (mem_univ i)).trans (hBound j)
    have hAllA (i : Fin 3) : block j i ⊆ A i := by
      intro x hx
      rcases mem_union.mp (hPhysical j i hx) with h | h
      · exact (mem_inter.mp (mem_sdiff.mp (hNew i h)).1).1
      · exact hR i h
    have hOld : ∀ i, flipThird (block j) i ⊆ flipThird G i := by
      exact flipThird_mono (fun i => (hBlockF j i).trans (hGF i))
    have hFresh (i : Fin 3) : F i ⊆ G i :=
      fun _ hx => hGF i (mem_union_left _ hx)
    obtain ⟨E,hE,hECost,hEO,hEB⟩ := place_balanced_block_from_menu (flipThird raw) (flipThird G)
      (block j) (hBal j hj) (fun h => hZero0 (hAllA 0 h)) (fun h => hZero1 (hAllA 1 h)) hOld
      ((Nat.mul_le_mul_left 8 (hPart 0)).trans_lt hLarge) shifts D hZeroShift hShift hShiftD (fun M hM => by
        obtain ⟨C,hC,hGood⟩ := hSupply M hM
        rw [flipThird_size]
        exact ⟨C,(Nat.add_le_add (Nat.mul_le_mul_left 10 hG) (Nat.mul_le_mul_left 2
          (Nat.mul_le_mul_right D (Nat.pow_le_pow_left (Nat.mul_le_mul_left 6 (hPart 0)) 2)))).trans_lt hC,hGood⟩)
    refine ⟨E,fun i x hx => ?_,hECost.trans (Nat.mul_le_mul_left 6 (hPart 0)),hEO,hEB⟩
    have hEi := hE i hx
    rw [flipThird_involutive,flipThird_involutive] at hEi
    obtain ⟨hRaw,hNo⟩ := mem_sdiff.mp hEi
    have hA : x ∈ A i := by
      by_contra ha
      exact hNo (hFresh i (mem_union_right _ (mem_sdiff.mpr ⟨hRaw,ha⟩)))
    exact mem_sdiff.mpr ⟨mem_inter.mpr ⟨hA,hRaw⟩,hNo⟩
  have hOccupied : tripleSize occupied+∑ j ∈ all, cost j ≤ budget := by
    have hUnion : tripleSize occupied ≤ tripleSize F+tripleSize Aux := by
      rw [tripleSize,tripleSize,tripleSize,← sum_add_distrib]
      exact sum_le_sum (fun i _ => card_union_le _ _)
    rw [hCostSum]
    change tripleSize Aux ≤ I.card*8 at hSize
    omega
  obtain ⟨Abs,hAbs,hCard,hMatch⟩ := pack_universal_absorber all ambient occupied Aux R block cost budget
    hOccupied hBlockF hNew (fun i x hx => mem_union_left _ (mem_union_left _ hx))
    hP (hL pieces hDisjoint hAway)
  refine ⟨Abs,fun i => (hAbs i).trans (sdiff_subset_sdiff inter_subset_left subset_rfl),?_,hMatch⟩
  rw [hCostSum] at hCard
  change tripleSize Aux ≤ I.card*8 at hSize
  omega

end

end HarmoniousTrees.CompactDense
