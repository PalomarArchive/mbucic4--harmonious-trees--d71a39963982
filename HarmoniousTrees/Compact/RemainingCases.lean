module

public import HarmoniousTrees.Compact.HubBranches
public import HarmoniousTrees.Compact.PaletteFlatCompletion
public import HarmoniousTrees.Compact.ReservoirEnvelope

@[expose] public section

/-! Combine the flat-quota and reservoir proofs with the subsequence argument. -/

namespace HarmoniousTrees.Compact

theorem reservoir_hub_branch : HubBranch false := by
  intro n G hn hTree profile _hStar hGrowing hHeavy
  exact profile.frequently_reservoir_rainbow hn hTree hGrowing hHeavy

theorem finiteTrees_of_dense_and_ordinary (hDense : DenseCompletion)
    (hOrdinary : HubBranch true) : MainTheoremOnFiniteTrees :=
  finiteTrees_of_compact_branches hDense flat_quota_completion hOrdinary reservoir_hub_branch

end HarmoniousTrees.Compact
