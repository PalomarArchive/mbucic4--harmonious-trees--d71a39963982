module

public import HarmoniousTrees.Compact.ReturnLayout
public import HarmoniousTrees.Compact.LeafRoutes

@[expose] public section

/-! Once the affine valuation is injective, the occupied sites and all
return interiors form one duplicate-free numerical inventory. -/

namespace HarmoniousTrees.Compact

variable {Batch Req Old : Type*} [DecidableEq Batch] [Fintype Batch]

theorem layout_sites_nodup {digit : Batch → ℤ} (old : Old → EarlierSite Batch) (paths : Req → TwoDigitPath digit)
    (values : Batch → ℤ) (hVal : Function.Injective (fun s => (layoutForm old paths s).eval values))
    (oldKeys : List Old) (requestKeys : List Req) (hOldKeys : oldKeys.Nodup) (hRequests : requestKeys.Nodup) :
    (oldKeys.map (fun i => ((old i).form digit).eval values) ++
      requestKeys.flatMap (fun r => ((paths r).leafRoute values).interior)).Nodup := by
  classical
  let positions : List Interior := [.last, .middle, .first]
  let ends := requestKeys.flatMap (fun r => positions.map (fun i => (r, i)))
  have hPositions : positions.Nodup := by decide
  have hEnds : ends.Nodup := by
    change (List.product requestKeys positions).Nodup
    exact hRequests.product hPositions
  let pointValues := fun s => (layoutForm old paths s).eval values
  let sites := (oldKeys.map Sum.inl : List (Old ⊕ (Req × Interior))) ++ ends.map Sum.inr
  have hSites : sites.Nodup := by
    refine List.nodup_append.mpr ⟨hOldKeys.map Sum.inl_injective, hEnds.map Sum.inr_injective, ?_⟩
    intro a ha b hb he
    obtain ⟨o, _, rfl⟩ := List.mem_map.mp ha
    obtain ⟨r, _, rfl⟩ := List.mem_map.mp hb
    cases he
  have hEqual : sites.map pointValues = oldKeys.map (fun i => ((old i).form digit).eval values) ++
      requestKeys.flatMap (fun r => ((paths r).leafRoute values).interior) := by
    simp only [sites, List.map_append, List.map_map, pointValues, Function.comp_def, layoutForm, Sum.elim_inl, Sum.elim_inr]
    congr 1
    simp only [ends, List.map_flatMap]
    apply congrArg (fun f => requestKeys.flatMap f)
    funext r
    rfl
  exact hEqual ▸ hSites.map hVal

end HarmoniousTrees.Compact
