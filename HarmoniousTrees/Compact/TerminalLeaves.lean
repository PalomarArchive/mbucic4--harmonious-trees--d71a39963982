module

public import HarmoniousTrees.Compact.ArrowExtension
public import HarmoniousTrees.Compact.PairCycles
public import HarmoniousTrees.Compact.PositiveChain

@[expose] public section

/-! Finish the integer labelling after the compact reservoir has paired the
core arrows. Remaining positive shifts extend the chain, and opposite
shifts are inserted as fresh two-cycles. -/

namespace HarmoniousTrees.Compact

variable {V : Type*} {G : SimpleGraph V}

private theorem terminal_balance_logic {oldRows oldCols top low chainRows chainCols cycleRows cycleCols : Prop}
    (hold : oldRows ↔ top ∨ oldCols)
    (hchain : low ∨ chainCols ↔ top ∨ chainRows)
    (hcycles : cycleRows ↔ cycleCols) :
    oldRows ∨ (chainRows ∨ cycleRows) ↔ low ∨ (oldCols ∨ (chainCols ∨ cycleCols)) := by
  tauto

/-- When the remaining leaf shifts are positive unmatched shifts and
opposite pairs, there is a complete integer labelling. Its least label is
the only missing colour, and paired shifts require only a linear interval. -/
theorem finish_terminal_leaves (pending : Set V) (parent : pending → (pendingᶜ : Set V))
    (hLeaf : ∀ v : pending, IsLeafAt G v.val (parent v).val)
    (old : (pendingᶜ : Set V) → ℤ) (hOldInj : Function.Injective old)
    (hOldColours : HasDistinctEdgeSums (G.induce pendingᶜ) old)
    (keys : List pending) (hKeys : keys.Nodup) (hCover : ∀ v, v ∈ keys)
    (top upper origin maxShift : ℤ) (slots : ℕ) (positive pairs : List ℤ)
    (hOrigin : top < origin) (hPositive : ∀ a ∈ positive, 0 < a)
    (hPair : ∀ a ∈ pairs, 0 < a ∧ a ≤ maxShift)
    (hOldBound : ∀ v, old v ∈ Set.Icc top upper)
    (hOldBalance : Set.range old = insert top (Set.range (fun e : (G.induce pendingᶜ).edgeSet => edgeSum old e.val)))
    (hOldMissing : top ∉ Set.range (fun e : (G.induce pendingᶜ).edgeSet => edgeSum old e.val))
    (hShift : (keys.map (old ∘ parent)).Perm (positive ++ (pairs.map (fun a => [a, -a])).flatten))
    [Finite V]
    (hRoom : 2 * ((Set.range old).ncard + positive.length + 2 * pairs.length) < slots + 1) :
    ∃ label : V → ℤ, Function.Injective label ∧ HasDistinctEdgeSums G label ∧
      (∀ v : (pendingᶜ : Set V), label v.val = old v) ∧
      (∀ v, label v ∈ Set.Icc (top - positive.sum) (max upper (origin + slots + maxShift))) ∧
      Set.range (fun e : G.edgeSet => edgeSum label e.val) = Set.range label \ {top - positive.sum} := by
  classical
  let R := Set.range old
  let C := Set.range (fun e : (G.induce pendingᶜ).edgeSet => edgeSum old e.val)
  let low := top - positive.sum
  let chain := positiveChain top positive
  let oldSites := (Set.finite_range old).toFinset
  let chainRows := (chain.map Prod.fst).toFinset
  let used := oldSites ∪ chainRows
  have hCard : oldSites.card = R.ncard := (Set.ncard_eq_toFinset_card _).symm
  have hOldMem (x : ℤ) : x ∈ oldSites ↔ x ∈ R := Set.Finite.mem_toFinset _
  have hRBalance : R = insert top C := hOldBalance
  have hChainLength : chain.length = positive.length := by
    have h := congrArg List.length (positiveChain_shifts top positive)
    simpa [chain] using h
  have hChainNum : chainRows.card ≤ positive.length := by
    unfold chainRows
    exact (List.toFinset_card_le _).trans (by simp [hChainLength])
  have hUsed : used.card ≤ R.ncard + positive.length :=
    (Finset.card_union_le oldSites chainRows).trans (Nat.add_le_add (by rw [hCard]) hChainNum)
  have hSlots : 2 * (used.card + 2 * pairs.length) < slots + 1 := by
    change 2 * (R.ncard + positive.length + 2 * pairs.length) < slots + 1 at hRoom
    omega
  obtain ⟨cycles, hCycShift, hCycRows, hCycCols, hCycBalance, hCyc⟩ :=
    place_opposite_pair_cycles pairs used origin maxShift slots hPair hSlots
  obtain ⟨hChainRows, hChainCols, hChain⟩ := positiveChain_bounds top positive hPositive
  let arrows := chain ++ cycles
  have hRowBound : ∀ x ∈ R, x ∈ Set.Icc top upper := by
    rintro x ⟨v, rfl⟩
    exact hOldBound v
  have hCCard (x : ℤ) (hx : x ∈ C) : top < x := by
    have hIn : x ∈ R := by rw [hRBalance]; exact Set.mem_insert_of_mem top hx
    have hR := hRowBound x hIn
    exact lt_of_le_of_ne hR.1 (fun he => hOldMissing (he.symm ▸ hx))
  have hLow : low ≤ top := sub_le_self _ (List.sum_nonneg fun a ha => (hPositive a ha).le)
  have hTopU : top ≤ upper := by
    have hIn : top ∈ R := by rw [hRBalance]; exact Set.mem_insert top C
    exact (hRowBound top hIn).2
  have hShift' : (keys.map (old ∘ parent)).Perm (arrows.map (fun a => a.2 - a.1)) := by
    simpa [arrows, chain, positiveChain_shifts, hCycShift] using hShift
  have hRows' : (arrows.map Prod.fst).Nodup := by
    rw [show arrows = chain ++ cycles from rfl, List.map_append]
    refine List.nodup_append.mpr ⟨hChainRows, hCycRows, ?_⟩
    intro x hx y hy he
    obtain ⟨a, ha, haEq⟩ := List.mem_map.mp hy
    have hxUsed : x ∈ used := Finset.mem_union_right _ (List.mem_toFinset.mpr hx)
    exact (hCyc a ha).1 ((haEq.trans he.symm).symm ▸ hxUsed)
  have hCols' : (arrows.map Prod.snd).Nodup := by
    rw [show arrows = chain ++ cycles from rfl, List.map_append]
    refine List.nodup_append.mpr ⟨hChainCols, hCycCols, ?_⟩
    intro x hx y hy he
    obtain ⟨a, ha, rfl⟩ := List.mem_map.mp hx
    obtain ⟨b, hb, rfl⟩ := List.mem_map.mp hy
    exact (not_lt_of_ge (hChain a ha).2.2) (he.symm ▸ hOrigin.trans_le (hCyc b hb).2.2.2.1)
  have hFresh' : ∀ a ∈ arrows, a.1 ∉ R := by
    intro a ha hx
    rcases List.mem_append.mp ha with h | h
    · exact (not_lt_of_ge (hRowBound _ hx).1) (hChain a h).1.2
    · exact (hCyc a h).1 (Finset.mem_union_left _ ((hOldMem _).mpr hx))
  have hDisjoint' : ∀ a ∈ arrows, a.2 ∉ C := by
    intro a ha hx
    rcases List.mem_append.mp ha with h | h
    · exact (not_lt_of_ge (hChain a h).2.2) (hCCard _ hx)
    · have hr : a.2 ∈ R := by rw [hRBalance]; exact Set.mem_insert_of_mem top hx
      exact (hCyc a h).2.1 (Finset.mem_union_left _ ((hOldMem _).mpr hr))
  have hNewBound' : ∀ a ∈ arrows, a.1 ∈ Set.Icc low (max upper (origin + slots + maxShift)) := by
    intro a ha
    rcases List.mem_append.mp ha with h | h
    · obtain ⟨hl, hu⟩ := (hChain a h).1
      exact ⟨hl, hu.le.trans (hTopU.trans (le_max_left _ _))⟩
    · obtain ⟨hl, hu⟩ := (hCyc a h).2.2.1
      exact ⟨hLow.trans (hOrigin.le.trans hl), hu.trans (le_max_right _ _)⟩
  have hBalance : R ∪ {x | x ∈ arrows.map Prod.fst} = insert low (C ∪ {x | x ∈ arrows.map Prod.snd}) := by
    ext x
    have h₁ : x = low ∨ x ∈ chain.map Prod.snd ↔ x = top ∨ x ∈ chain.map Prod.fst := by
      simpa only [List.mem_cons] using (positiveChain_balanced top positive).mem_iff (a := x)
    have h₂ : x ∈ cycles.map Prod.fst ↔ x ∈ cycles.map Prod.snd := hCycBalance.mem_iff
    have h₃ : x ∈ R ↔ x = top ∨ x ∈ C := by
      rw [hRBalance]
      exact Set.mem_insert_iff
    simp only [Set.mem_union, Set.mem_insert_iff, Set.mem_ofPred_eq, arrows, List.map_append, List.mem_append]
    exact terminal_balance_logic h₃ h₁ h₂
  have hMissing : low ∉ C ∪ {x | x ∈ arrows.map Prod.snd} := by
    rintro (h | h)
    · exact (not_lt_of_ge hLow) (hCCard low h)
    · obtain ⟨a, ha, he⟩ := List.mem_map.mp h
      rcases List.mem_append.mp ha with h | h
      · exact (not_lt_of_ge he.le) (hChain a h).2.1
      · have hUpper := (hCyc a h).2.2.2.1
        omega
  apply extend_from_balanced_arrow_plan pending parent hLeaf old hOldInj hOldColours keys hKeys hCover
    arrows hShift' hRows' hCols' hFresh' hDisjoint' low _ _ hNewBound' hBalance hMissing
  exact fun v => ⟨hLow.trans (hOldBound v).1, (hOldBound v).2.trans (le_max_left _ _)⟩

end HarmoniousTrees.Compact
