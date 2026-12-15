module

public import HarmoniousTrees.Compact.ProfileQuotas
public import HarmoniousTrees.Compact.ProfileRankSeed
public import HarmoniousTrees.Compact.ReservoirHubQuotas

@[expose] public section

/-! Transport the remaining finite quotas from skeleton vertices back to
the fixed hub indices of the profile. -/

namespace HarmoniousTrees.Compact.MultiHubLabels

open ReservoirCoreSetup.RequestSeed
open scoped BigOperators

variable {V U D : Type*} [DecidableEq V] [DecidableEq U] [Fintype D]
variable {k : ℕ} {lim : Fin k → ℝ} (labels : MultiHubLabels lim)

theorem negativeReservoirHubs_mem (embed : Fin k ↪ V) (v : V) :
    v ∈ negativeReservoirHubs (Finset.univ.map embed) (embed labels.positive) (embed labels.root) ↔
      ∃ j ∈ labels.negativeIndices, embed j = v := by
  constructor
  · intro hv
    obtain ⟨hHub, hNeg⟩ := Finset.mem_sdiff.mp hv
    obtain ⟨j, _, rfl⟩ := Finset.mem_map.mp hHub
    refine ⟨j, (labels.mem_negativeIndices j).mpr ⟨?_, ?_⟩, rfl⟩
    · intro h
      apply hNeg
      exact Finset.mem_insert.mpr (Or.inl (congrArg embed h))
    · intro h
      apply hNeg
      exact Finset.mem_insert.mpr (Or.inr (Finset.mem_singleton.mpr (congrArg embed h)))
  · rintro ⟨j, hj, rfl⟩
    obtain ⟨hRoot, hPos⟩ := (labels.mem_negativeIndices j).mp hj
    refine Finset.mem_sdiff.mpr ⟨Finset.mem_map.mpr ⟨j, Finset.mem_univ _, rfl⟩, ?_⟩
    rw [Finset.mem_insert, Finset.mem_singleton]
    exact fun h => h.elim (fun he => hRoot (embed.injective he)) (fun he => hPos (embed.injective he))

theorem embedded_negative_quota_perm (embed : Fin k ↪ V) (available : V → Finset U) (chosen : D ↪ U) :
    (remainingHubQuotas available (embeddedHubLabel embed labels.label) chosen (Finset.univ.map embed)
      (embed labels.positive) (embed labels.root)).Perm
    (labels.negativeQuotas (fun j => (unusedAt available chosen (embed j)).card)) := by
  let neg := negativeReservoirHubs (Finset.univ.map embed) (embed labels.positive) (embed labels.root)
  have hPerm : neg.toList.Perm (labels.negativeIndices.toList.map embed) := by
    refine (List.perm_ext_iff_of_nodup (Finset.nodup_toList _) ((Finset.nodup_toList _).map embed.injective)).mpr ?_
    intro v
    simpa only [List.mem_map, Finset.mem_toList] using labels.negativeReservoirHubs_mem embed v
  let f (v : V) := ((embeddedHubLabel embed labels.label v).natAbs, (unusedAt available chosen v).card)
  change (neg.toList.map f).Perm _
  simpa only [List.map_map, Function.comp_def, f, embeddedHubLabel_apply, negativeQuotas] using hPerm.map f

theorem embedded_quota_displacement (embed : Fin k ↪ V) (available : V → Finset U) (chosen : D ↪ U) :
    let quotas := remainingHubQuotas available (embeddedHubLabel embed labels.label) chosen (Finset.univ.map embed)
      (embed labels.positive) (embed labels.root)
    let q (j : Fin k) := (unusedAt available chosen (embed j)).card
    (quotaShifts labels.B (q labels.positive) quotas).sum = ∑ j, labels.label j * (q j : ℤ) := by
  intro quotas q
  have hPerm := labels.embedded_negative_quota_perm embed available chosen
  have hShift := (hPerm.map (fun p : ℕ × ℕ => List.replicate p.2 (-(p.1 : ℤ)))).flatten
  have hSums : (quotaShifts labels.B (q labels.positive) quotas).sum =
      (quotaShifts labels.B (q labels.positive) (labels.negativeQuotas q)).sum := by
    exact (List.Perm.append_left (List.replicate (q labels.positive) (labels.B : ℤ)) hShift).sum_eq
  exact hSums.trans (labels.quota_displacement q)

end HarmoniousTrees.Compact.MultiHubLabels
