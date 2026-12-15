module

public import HarmoniousTrees.Compact.DensePathJointSample
public import HarmoniousTrees.Compact.DensePathDistance
public import HarmoniousTrees.Compact.DensePathFill
public import HarmoniousTrees.Compact.DensePathGeometry
public import HarmoniousTrees.Compact.DensePathElimination
public import HarmoniousTrees.Compact.ExactConcreteBlock

@[expose] public section

/-! The marks, translated slots, and pairs used by the closing argument
are the ones sampled in the joint probability space. -/

open Finset
open scoped Classical

namespace HarmoniousTrees.CompactDense

open DenseExact Compact HallPaige

noncomputable section

variable {n : ℕ} [NeZero n]

def densePathSample (draw : ZMod n → PathCoin) : CyclicParts n :=
  pathRequestedParts densePathLabelSteps densePathUsedSteps densePathColorSteps draw

theorem expanded_densePathSample (draw : ZMod n → PathCoin) :
    expandedPathSample (densePathSample draw) =
      pathModel densePathLabelSteps densePathUsedSteps densePathColorSteps draw := by
  let X := pathStarts densePathLabelSteps draw
  funext i
  fin_cases i
  · change univ.image (densePathSlot X) = translates X densePathUsedSteps
    ext z
    constructor
    · intro hz
      obtain ⟨⟨x,j⟩,_,rfl⟩ := mem_image.mp hz
      refine mem_biUnion.mpr ⟨x.val,x.property,mem_image.mpr ⟨j.val • (2 : ZMod n),?_,rfl⟩⟩
      fin_cases j <;> norm_num [densePathUsedSteps,nsmul_eq_mul]
    · intro hz
      obtain ⟨x,hx,hy⟩ := mem_biUnion.mp hz
      obtain ⟨d,hd,rfl⟩ := mem_image.mp hy
      simp only [densePathUsedSteps,mem_insert,mem_singleton] at hd
      rcases hd with rfl | rfl | rfl
      · exact mem_image.mpr ⟨(⟨x,hx⟩,0),mem_univ _,by simp [densePathSlot]⟩
      · exact mem_image.mpr ⟨(⟨x,hx⟩,1),mem_univ _,by simp [densePathSlot]⟩
      · exact mem_image.mpr ⟨(⟨x,hx⟩,2),mem_univ _,by norm_num [densePathSlot,nsmul_eq_mul]⟩
  · rfl
  · rfl

theorem densePathSample_colours (draw : ZMod n → PathCoin) :
    pathColourPairSet (densePathSample draw 2) 2 =
      pathReservedColours densePathLabelSteps densePathUsedSteps densePathColorSteps draw := by
  let Z := densePathSample draw 2
  change pathColourPairSet Z 2 = translates Z densePathColorSteps
  ext z
  constructor
  · intro hz
    obtain ⟨⟨x,s⟩,hx,rfl⟩ := mem_image.mp hz
    refine mem_biUnion.mpr ⟨x,(mem_product.mp hx).1,mem_image.mpr ⟨if s then 2 else 0,?_,rfl⟩⟩
    cases s <;> simp [densePathColorSteps]
  · intro hz
    obtain ⟨x,hx,hy⟩ := mem_biUnion.mp hz
    obtain ⟨d,hd,rfl⟩ := mem_image.mp hy
    simp only [densePathColorSteps,mem_insert,mem_singleton] at hd
    rcases hd with rfl | rfl
    · exact mem_image.mpr ⟨(x,false),mem_product.mpr ⟨hx,mem_univ _⟩,rfl⟩
    · exact mem_image.mpr ⟨(x,true),mem_product.mpr ⟨hx,mem_univ _⟩,rfl⟩

theorem densePathSample_pair_inj (draw : ZMod n → PathCoin) (hn : 2<n) :
    PathPairInj (densePathSample draw 2) := by
  let d (s : Bool) : ZMod n := if s then 2 else 0
  have h2 : (2 : ZMod n) ≠ 0 := by
    intro h
    have hv := ZMod.val_natCast_of_lt hn
    norm_num at hv
    rw [h,ZMod.val_zero] at hv
    contradiction
  have hd (s : Bool) : d s ∈ densePathColorSteps := by cases s <;> simp [d,densePathColorSteps]
  rintro ⟨x,s⟩ hx ⟨y,t⟩ hy he
  have hX : retainedMark densePathColorSteps (fun z => (draw z).2.2) x :=
    (mem_filter.mp (mem_product.mp hx).1).2
  have hY : retainedMark densePathColorSteps (fun z => (draw z).2.2) y :=
    (mem_filter.mp (mem_product.mp hy).1).2
  obtain ⟨a,b⟩ := retained_translate_injective hX hY (hd s) (hd t) he
  exact Prod.ext a (by cases s <;> cases t <;> simp_all [d,Ne.symm h2])

set_option maxRecDepth 6000 in
theorem densePathSample_supply (draw : ZMod n → PathCoin) (hn : 6800 ≤ n)
    {p : ℝ} (hp : 0 ≤ p)
    (hMenu : PathMenuSuccess densePathLabelSteps densePathUsedSteps densePathColorSteps p draw)
    (E : ℕ) (hRoom : 120*((E : ℝ)+1)+2176 ≤ (n : ℝ)*pathMenuProbability p/4) :
    let shifts := pathMenuShifts (densePathLabelSteps (n := n)) densePathColorSteps
    ∀ M : SignedMenu n, signedMenuCompatible M shifts →
      ∃ choices : Finset (ZMod n),
        10*(12*(E+1))+2*(requestConflicts (univ : Finset (Fin 8)) exceptionalPart shifts).card < choices.card ∧
        ∀ z ∈ choices, ∀ i ∈ signedMenuActive M,
          signedMenuValue M i z ∈ densePathSample draw (signedMenuPart M i) := by
  intro shifts M hM
  obtain ⟨hS,_,hC⟩ := densePathStep_cards (n := n) (by omega)
  have hShift : ∀ i j, (shifts i j).card ≤ 17 := path_menu_shifts_card _ _ hS.le hC.le
  let event := pathMenuEvent (n := n) densePathLabelSteps densePathUsedSteps densePathColorSteps
  let good := successfulTrials (signedMenuTrials M shifts) (event M) draw
  have hGood : (n : ℝ)*pathMenuProbability p/4 < good.card :=
    signed_menu_success_has_supply shifts 17 hShift (by omega) event
      (p := pathMenuProbability p) (by unfold pathMenuProbability; positivity) draw hMenu M hM
  have hCount : 120*(E+1)+2176 < good.card := by exact_mod_cast hRoom.trans_lt hGood
  have hConf := request_conflicts_card_le (univ : Finset (Fin 8)) exceptionalPart shifts 17 hShift
  rw [card_univ,Fintype.card_fin] at hConf
  exact ⟨good,by omega,fun z hz => (mem_successfulTrials _ _ _ _).mp hz |>.2⟩

end
end HarmoniousTrees.CompactDense
