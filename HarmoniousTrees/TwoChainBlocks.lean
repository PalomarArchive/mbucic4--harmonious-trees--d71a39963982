module

public import HarmoniousTrees.TwoRootedChains

@[expose] public section

/-! Split the closed chain into the colours supplied by its two forests and four possible trees. -/

namespace HarmoniousTrees.TwoRootedChains

open RootedChains

theorem GroupPlan.raw_chain_colours (plan : GroupPlan) (side : Bool) :
    colours rawAdd (rawFirst start) (plan.rawShifts side) =
      (colours plus start plan.first).map rawFirst ++
        (colours plus start plan.second).map (rawSecond plan.x (plan.epsilon side)) := by
  have hFirst := map_chain_colours plus rawAdd rawFirst raw_first_add start plan.first
  have hOut := map_chain_output plus rawAdd rawFirst raw_first_add start plan.first
  have hSecond := map_chain_colours plus rawAdd (rawSecond plan.x (plan.epsilon side))
    (raw_second_add plan.x (plan.epsilon side)) start plan.second
  rw [raw_second_input] at hSecond
  rw [GroupPlan.rawShifts, chain_colours_append, hFirst, hOut,
    ← show plan.x = output plus start plan.first from rfl, hSecond]

def GroupPlan.blockColours (plan : GroupPlan) (side : Bool) (f : RawRow → ForkForm) : List ForkForm :=
  (colours plus start plan.first).map (f ∘ rawFirst) ++
    (colours plus start plan.second).map (f ∘ rawSecond plan.x (plan.epsilon side))

def GroupPlan.rootColours (plan : GroupPlan) (side : Bool) (S : Int) (f : RawRow → ForkForm) : List ForkForm :=
  List.zipWith forkAdd ((plan.roots side).map f) ((plan.rootShifts side).map (axisForm S))

theorem TwoChainPlan.colours_by_block (plan : TwoChainPlan) :
    plan.colours = plan.firstGroup.rootColours true plan.scale plan.firstForm ++
      (plan.secondGroup.rootColours false plan.scale plan.secondForm ++
        ((RootedChains.colours plus start plan.eForest.shifts).map (forestForm true plan.scale) ++
          (plan.firstGroup.blockColours true plan.firstForm ++
            ((RootedChains.colours plus start plan.fForest.shifts).map (forestForm false plan.scale) ++
              plan.secondGroup.blockColours false plan.secondForm)))) := by
  have hE := map_chain_output plus forkAdd (forestForm true plan.scale) (forest_form_add true plan.scale)
    start plan.eForest.shifts
  have hF := map_chain_output plus forkAdd (forestForm false plan.scale) (forest_form_add false plan.scale)
    start plan.fForest.shifts
  change output forkAdd plan.input (plan.eForest.shifts.map (forestForm true plan.scale)) =
    forestForm true plan.scale plan.eForest.terminal at hE
  change _ = forestForm false plan.scale plan.fForest.terminal at hF
  have cE := map_chain_colours plus forkAdd (forestForm true plan.scale) (forest_form_add true plan.scale)
    start plan.eForest.shifts
  have cF := map_chain_colours plus forkAdd (forestForm false plan.scale) (forest_form_add false plan.scale)
    start plan.fForest.shifts
  change RootedChains.colours forkAdd plan.input (plan.eForest.shifts.map (forestForm true plan.scale)) = _ at cE
  dsimp only [TwoChainPlan.colours, TwoChainPlan.chainShifts, GroupPlan.rootColours]
  rw [chain_colours_append, cE, hE, ← plan.first_form_input, chain_colours_append,
    plan.first_chain_output, chain_colours_append, cF, hF, ← plan.second_form_input,
    map_chain_colours rawAdd forkAdd _ plan.first_form_add, GroupPlan.raw_chain_colours,
    map_chain_colours rawAdd forkAdd _ plan.second_form_add, GroupPlan.raw_chain_colours]
  simp only [GroupPlan.blockColours, List.map_append, List.map_map]

end HarmoniousTrees.TwoRootedChains
