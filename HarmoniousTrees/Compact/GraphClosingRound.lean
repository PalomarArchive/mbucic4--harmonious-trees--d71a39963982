module

public import HarmoniousTrees.Compact.PatchTransfer
public import HarmoniousTrees.Compact.ForestPatch
public import HarmoniousTrees.Compact.ClosingInterval

@[expose] public section

/-! The actual graph patches for the ordinary list, three forests, and
hub interval have cancelling endpoint colours. -/

namespace HarmoniousTrees.Compact.PartialRows.Patch

open RootedChains TwoRootedChains

variable {V : Type*} [DecidableEq V] {parent : V → V} {root : V}
  {P : PartialRows parent root}

theorem arrow_transfer (Q : P.Patch) (edges : List (ℤ × ℤ))
    (hRestore : Q.restore = ∅)
    (hRows : Q.newRows.map Prod.snd = edges.map Prod.fst)
    (hColours : (Q.newRows.map Prod.fst).map Q.apply.colour = edges.map Prod.snd)
    {input output : List ℤ}
    (h : (input ++ edges.map Prod.snd).Perm (edges.map Prod.fst ++ output)) :
    Q.Transfer input output := by
  have hTemp : Q.restoredChildren = [] := by simp [restoredChildren,hRestore]
  simpa only [Transfer,support,hTemp,hRows,hColours,List.nil_append,List.map_nil] using h

theorem forest_transfer (Q : P.Patch) (shifts : List RawRow) (w x : ℤ)
    (hRestore : Q.restore = ∅)
    (hRows : Q.newRows.map Prod.snd = (labels rawAdd rawStart shifts).map (evalRaw w x))
    (hColours : (Q.newRows.map Prod.fst).map Q.apply.colour =
      (RootedChains.colours rawAdd rawStart shifts).map (evalRaw w x)) :
    Q.Transfer [w] [evalRaw w x (output rawAdd rawStart shifts)] := by
  have h := congrArg (List.map (evalRaw w x)) (chain_balance rawAdd rawStart shifts)
  simp only [List.map_cons,List.map_append,List.map_nil,evalRaw_start] at h
  have hTemp : Q.restoredChildren = [] := by simp [restoredChildren,hRestore]
  simpa only [Transfer,support,hTemp,hRows,hColours,List.singleton_append,
    List.nil_append,List.map_nil] using List.Perm.of_eq h

theorem hub_interval_transfer {A B s d : ℤ} (I : IntervalPath A B s d)
    (Q : P.Patch) (hRestore : Q.restore = ∅)
    (hRows : Q.newRows.map Prod.snd = I.arrows.map Prod.fst)
    (hColours : (Q.newRows.map Prod.fst).map Q.apply.colour = I.arrows.map Prod.snd) :
    Q.Transfer [s-d] [s] := by
  apply Q.arrow_transfer I.arrows hRestore hRows hColours
  exact I.balance.symm.trans (List.perm_append_singleton _ _).symm

/-- Closing the colour round preserves the missing label on the graph
after all five patches. -/
theorem close_graph_round (w v s₀ s t missing : ℤ)
    (ordinary : P.Patch) (first : ordinary.apply.Patch) (interval : first.apply.Patch)
    (second : interval.apply.Patch) (third : second.apply.Patch)
    (hP : P.Balanced missing)
    (hOrdinary : ordinary.Transfer [w] [v])
    (hFirst : first.Transfer [v] [s₀])
    (hInterval : interval.Transfer [s₀] [s])
    (hSecond : second.Transfer [s] [t])
    (hThird : third.Transfer [t] [w]) : third.apply.Balanced missing := by
  rw [transfer_iff_global] at hOrdinary hFirst hInterval hSecond hThird
  apply List.perm_iff_count.mpr
  intro a
  have h₁ := List.perm_iff_count.mp hOrdinary a
  have h₂ := List.perm_iff_count.mp hFirst a
  have h₃ := List.perm_iff_count.mp hInterval a
  have h₄ := List.perm_iff_count.mp hSecond a
  have h₅ := List.perm_iff_count.mp hThird a
  have h₆ := List.perm_iff_count.mp hP a
  simp only [List.count_append,List.count_cons,List.count_nil] at h₁ h₂ h₃ h₄ h₅ h₆ ⊢
  omega

end HarmoniousTrees.Compact.PartialRows.Patch
