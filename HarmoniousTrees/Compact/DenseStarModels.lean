module

public import HarmoniousTrees.Compact.PathMenuCompatibility
public import HarmoniousTrees.Compact.LeafStatistics
public import HarmoniousTrees.Compact.ProductTail

@[expose] public section

/-! The reserved label and colour sets have constant marginals and bounded footprints. -/

open Finset
open scoped BigOperators Classical

namespace HarmoniousTrees.CompactDense

open DenseExact

noncomputable section

variable {n : ℕ} [NeZero n]

private theorem probability_disjoint_or {Ω : Type*} [Fintype Ω] (μ : FiniteLaw Ω) (A B : Ω → Prop)
    (h : ∀ x, ¬(A x ∧ B x)) : μ.probability (fun x => A x ∨ B x)=μ.probability A+μ.probability B := by
  simp only [FiniteLaw.probability,← sum_add_distrib]
  apply sum_congr rfl
  intro x _
  by_cases ha : A x <;> by_cases hb : B x <;> simp [ha,hb]
  exact (h x ⟨ha,hb⟩).elim

def leafReservedLabels (draw : ZMod n → Fin 3) : Finset (ZMod n) := leafModel draw 0 ∪ leafModel draw 1

def leafReservedColours (common : Bool) (draw : ZMod n → Fin 3) : Finset (ZMod n) :=
  if common then leafModel draw 0 ∪ leafModel draw 2 else leafModel draw 2

theorem leaf_reserved_marginals {p : ℝ} (hp : 0 ≤ p) (hP : p ≤ 1/4) (common : Bool) (x : ZMod n) :
    let law := FiniteLaw.product (fun _ : ZMod n => exteriorLaw p hp hP)
    law.probability (fun draw => x ∈ leafReservedLabels draw)=2*p ∧
      law.probability (fun draw => x ∈ leafReservedColours common draw)=(if common then 2*p else p) := by
  intro law
  have hOne (c : Fin 3) (hc : c ≠ 0) : law.probability (fun draw => draw x=c)=p := by
    rw [show law.probability (fun draw => draw x=c)=(exteriorLaw p hp hP).weight c from
      product_coordinate_atom _ x c]
    fin_cases c <;> simp_all [exteriorLaw,exteriorWeight]
  have hBoth : law.probability (fun draw => draw x=1 ∨ draw x=2)=2*p := by
    rw [probability_disjoint_or law _ _ (fun _ h => (show (1 : Fin 3) ≠ 2 by decide) (h.1.symm.trans h.2)),
      hOne 1 (by decide),hOne 2 (by decide)]
    ring
  constructor
  · simpa [leafReservedLabels,leafModel,sampledSet] using hBoth
  · cases common
    · simpa [leafReservedColours,leafModel,sampledSet] using hOne 2 (by decide)
    · simpa [leafReservedColours,leafModel,sampledSet] using hBoth

theorem leaf_reserved_local (common : Bool) (x : ZMod n) (u v : ZMod n → Fin 3) (h : u x=v x) :
    (x ∈ leafReservedLabels u ↔ x ∈ leafReservedLabels v) ∧
      (x ∈ leafReservedColours common u ↔ x ∈ leafReservedColours common v) := by
  cases common <;> simp [leafReservedLabels,leafReservedColours,leafModel,sampledSet,h]

def pathReservedLabels (steps used colors : Finset (ZMod n)) (draw : ZMod n → PathCoin) : Finset (ZMod n) :=
  pathModel steps steps colors draw 0 ∪ pathModel steps used colors draw 1

def pathReservedColours (steps used colors : Finset (ZMod n)) (draw : ZMod n → PathCoin) : Finset (ZMod n) :=
  translates (pathModel steps used colors draw 2) colors

private theorem pathReservedColours_membership (steps used colors : Finset (ZMod n)) (x : ZMod n)
    (draw : ZMod n → PathCoin) : x ∈ pathReservedColours steps used colors draw ↔
    ∃ d ∈ colors, retainedMark colors (fun y => (draw y).2.2) (x-d) :=
  mem_translated_starts colors colors (fun y => ((draw y).2.2,false,false)) x

def pathReserveOffsets (steps colors : Finset (ZMod n)) : Finset (ZMod n) :=
  pathFootprintOffsets steps colors ∪
    colors.biUnion fun d => (insert 0 (blockingOffsets colors)).image (fun u => u-d)

theorem path_reserve_offsets_card (steps colors : Finset (ZMod n))
    (hSteps : steps.card ≤ 4) (hColors : colors.card ≤ 2) : (pathReserveOffsets steps colors).card ≤ 83 := by
  have hC : (insert 0 (blockingOffsets colors)).card ≤ 5 :=
    (card_insert_le _ _).trans ((Nat.add_le_add_right ((card_blockingOffsets_le colors).trans
      (Nat.pow_le_pow_left hColors 2)) 1).trans_eq (by decide))
  have hU : (colors.biUnion fun d => (insert 0 (blockingOffsets colors)).image (fun u => u-d)).card ≤ 10 :=
    card_biUnion_le.trans ((sum_le_sum (fun _ _ => card_image_le.trans hC)).trans (by
      rw [sum_const]
      change colors.card*5 ≤ 10
      omega))
  exact (card_union_le _ _).trans (add_le_add (path_footprint_offsets_card_le steps colors hSteps hColors) hU)

theorem path_reserve_local (steps used colors : Finset (ZMod n)) (hUsed : used ⊆ steps)
    (x : ZMod n) (u v : ZMod n → PathCoin)
    (h : ∀ δ ∈ pathReserveOffsets steps colors, u (x+δ)=v (x+δ)) :
    (x ∈ pathReservedLabels steps used colors u ↔ x ∈ pathReservedLabels steps used colors v) ∧
      (x ∈ pathReservedColours steps used colors u ↔ x ∈ pathReservedColours steps used colors v) := by
  have hAgree (δ : ZMod n) (hδ : δ ∈ pathFootprintOffsets steps colors) := h δ (mem_union_left _ hδ)
  constructor
  · simp only [pathReservedLabels,mem_union,path_membership_local steps steps colors Subset.rfl x 0 u v hAgree,
      path_membership_local steps used colors hUsed x 1 u v hAgree]
  · rw [pathReservedColours_membership,pathReservedColours_membership]
    apply exists_congr
    intro d
    apply and_congr_right
    intro hd
    apply retainedMark_local
    intro y hy
    have hOffset (j : ZMod n) (hj : j ∈ insert 0 (blockingOffsets colors)) :
        j-d ∈ pathReserveOffsets steps colors := mem_union_right _ (mem_biUnion.mpr ⟨d,hd,mem_image_of_mem _ hj⟩)
    rcases mem_insert.mp hy with rfl | hy
    · have he := congrArg (fun z : PathCoin => z.2.2) (h (0-d) (hOffset 0 (mem_insert_self _ _)))
      simpa only [zero_sub,← sub_eq_add_neg] using he
    · obtain ⟨j,hj,rfl⟩ := mem_image.mp hy
      have he := congrArg (fun z : PathCoin => z.2.2) (h (j-d) (hOffset j (mem_insert_of_mem hj)))
      simpa only [show x+(j-d)=x-d+j by abel] using he

theorem path_reserved_marginals (steps used colors : Finset (ZMod n)) (hUsed : used ⊆ steps)
    (hSteps : steps.card=4) (hCount : used.card=3) (hColors : colors.card=2)
    {p qx qy qz : ℝ} (hx : 0 ≤ qx) (hy : 0 ≤ qy) (hz : 0 ≤ qz)
    (hx' : qx ≤ 1/4) (hy' : qy ≤ 1/4) (hz' : qz ≤ 1/4)
    (hDensity : ∀ x i, (FiniteLaw.product (fun _ : ZMod n => pathCoinLaw qx qy qz hx hy hz hx' hy' hz')).probability
      (fun draw => x ∈ pathModel steps used colors draw i)=p) (x : ZMod n) :
    let law := FiniteLaw.product (fun _ : ZMod n => pathCoinLaw qx qy qz hx hy hz hx' hy' hz')
    law.probability (fun draw => x ∈ pathReservedLabels steps used colors draw)=7*p/3 ∧
      law.probability (fun draw => x ∈ pathReservedColours steps used colors draw)=2*p := by
  intro law
  obtain ⟨hStart,_,hCol⟩ := path_model_density steps used colors hUsed x hx hy hz hx' hy' hz'
  have hX : qx*(1-qx)^(blockingOffsets steps).card=p/3 := by
    rw [hDensity x 0,hCount,Nat.cast_ofNat] at hStart
    linarith
  have hZ : qz*(1-qz)^(blockingOffsets colors).card=p := by
    rw [hDensity x 2] at hCol
    exact hCol.symm
  constructor
  · simp only [pathReservedLabels,mem_union]
    rw [probability_disjoint_or law _ _ ?_,(path_model_density steps steps colors Subset.rfl x hx hy hz hx' hy' hz').1,
      hDensity x 1,hX,hSteps,Nat.cast_ofNat]
    · ring
    · intro draw h
      have h₂ := ((mem_filter.mp h.2).2).2
      exact h₂ h.1
  · let P (marks : ZMod n → Bool) := ∃ d ∈ colors, retainedMark colors marks (x-d)
    have hPu : (fun draw => x ∈ pathReservedColours steps used colors draw) =
      (fun draw : ZMod n → PathCoin => P (fun g => (draw g).2.2)) :=
      funext fun draw => propext (pathReservedColours_membership steps used colors x draw)
    rw [hPu]
    change (FiniteLaw.product (fun _ : ZMod n => (bernoulliLaw qx hx hx').pair
      ((bernoulliLaw qy hy hy').pair (bernoulliLaw qz hz hz')))).probability (fun draw => P (fun g => (draw g).2.2)) = _
    rw [product_right_channel_probability (bernoulliLaw qx hx hx') _ (fun draw : ZMod n → Bool × Bool => P (fun g => (draw g).2)),
      product_right_channel_probability (bernoulliLaw qy hy hy') (bernoulliLaw qz hz hz') P]
    rw [show (FiniteLaw.product (fun _ : ZMod n => bernoulliLaw qz hz hz')).probability P = _ from
      translated_starts_density colors colors Subset.rfl x hz hz',hZ,hColors,Nat.cast_ofNat]

end

end HarmoniousTrees.CompactDense
