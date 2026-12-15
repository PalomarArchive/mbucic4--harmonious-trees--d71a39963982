module

public import HarmoniousTrees.RootedChains
public import HarmoniousTrees.Compact.Interval

@[expose] public section

/-! Colour balance of the ordinary path, three closing chains, and optional
hub-leaf interval. -/

namespace HarmoniousTrees.Compact

open RootedChains

theorem closing_cycle_balance {A : Type} [DecidableEq A] (add : A → A → A)
    (w v s₀ s t : A) (ordinary first second third bridgeLabels bridgeColours : List A)
    (hOrdinary : output add w ordinary = v) (hFirst : output add v first = s₀)
    (hBridge : (s :: bridgeLabels).Perm (s₀ :: bridgeColours))
    (hSecond : output add s second = t) (hThird : output add t third = w) :
    (colours add w ordinary ++ colours add v first ++ bridgeColours ++
      colours add s second ++ colours add t third).Perm
    (labels add w ordinary ++ labels add v first ++ bridgeLabels ++
      labels add s second ++ labels add t third) := by
  apply List.perm_iff_count.mpr
  intro a
  have h₀ := congrArg (List.count a) (chain_balance add w ordinary)
  have h₁ := congrArg (List.count a) (chain_balance add v first)
  have h₂ := congrArg (List.count a) (chain_balance add s second)
  have h₃ := congrArg (List.count a) (chain_balance add t third)
  have hB := List.perm_iff_count.mp hBridge a
  simp only [hOrdinary,hFirst,hSecond,hThird,List.count_append,List.count_cons,List.count_nil]
    at h₀ h₁ h₂ h₃ hB ⊢
  omega

theorem closing_cycle_balance_with_interval {A B s d : ℤ} (P : IntervalPath A B s d)
    (w v t : ℤ) (ordinary first second third : List ℤ)
    (hOrdinary : output Int.add w ordinary = v)
    (hFirst : output Int.add v first = s-d)
    (hSecond : output Int.add s second = t) (hThird : output Int.add t third = w) :
    (colours Int.add w ordinary ++ colours Int.add v first ++ P.arrows.map Prod.snd ++
      colours Int.add s second ++ colours Int.add t third).Perm
    (labels Int.add w ordinary ++ labels Int.add v first ++ P.arrows.map Prod.fst ++
      labels Int.add s second ++ labels Int.add t third) :=
  closing_cycle_balance Int.add w v (s-d) s t ordinary first second third
    (P.arrows.map Prod.fst) (P.arrows.map Prod.snd) hOrdinary hFirst P.balance hSecond hThird

end HarmoniousTrees.Compact
