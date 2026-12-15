module

public import HarmoniousTrees.Compact.QuotaRotations
public import HarmoniousTrees.ResidualLeafRoutes

@[expose] public section

/-! Convert the exact rotation packing to a labelling of the remaining leaves. -/

namespace HarmoniousTrees.Compact

variable {V : Type*} {G : SimpleGraph V}

theorem extend_by_rotations (pending : Set V) (parent : pending → (pendingᶜ : Set V))
    (hLeaf : ∀ v : pending, IsLeafAt G v.val (parent v).val)
    (old : (pendingᶜ : Set V) → ℤ) (hInj : Function.Injective old)
    (hOld : HasDistinctEdgeSums (G.induce pendingᶜ) old)
    (keys : List pending) (hKeys : keys.Nodup) (hCover : ∀ v, v ∈ keys)
    {X : Finset ℤ} {z lo hi : ℤ} (hz : z ∈ X)
    (hLabels : Set.range old = (X : Set ℤ))
    (hOldColours : Set.range (fun e : (G.induce pendingᶜ).edgeSet => edgeSum old e.val) =
      (X.erase z : Set ℤ))
    (hBounds : ∀ x ∈ X, x ∈ Set.Icc lo hi)
    (P : ResidualRotation X z lo hi (keys.map (old ∘ parent))) :
    ∃ label : V → ℤ, Function.Injective label ∧ HasDistinctEdgeSums G label ∧
      Set.MapsTo (edgeSum label) G.edgeSet (Set.range label) ∧
      (∀ v : (pendingᶜ : Set V), label v.val = old v) ∧
      ∀ v, label v ∈ Set.Ico (lo - P.below) (hi + P.above + 1) := by
  classical
  obtain ⟨index,hIndex⟩ := index_matching_arrows keys hKeys hCover (old ∘ parent) P.arrows P.shifts_perm.symm
  let row (v : pending) : ℤ := P.arrows[(index.symm v).val].1
  let col (v : pending) : ℤ := P.arrows[(index.symm v).val].2
  have hEntry (v : pending) : (row v,col v) ∈ P.arrows := List.getElem_mem _
  have hMatch (v : pending) : row v + old (parent v) = col v := by
    have h := hIndex (index.symm v)
    rw [index.apply_symm_apply] at h
    change col v - row v = old (parent v) at h
    omega
  have hRows : Function.Injective row := by
    intro u v h
    apply index.symm.injective
    apply Fin.ext
    apply (P.rows_nodup.getElem_inj (hi := by simp) (hj := by simp)).mp
    simpa only [List.getElem_map] using h
  have hCols : Function.Injective col := by
    intro u v h
    apply index.symm.injective
    apply Fin.ext
    apply (P.columns_nodup.getElem_inj (hi := by simp) (hj := by simp)).mp
    simpa only [List.getElem_map] using h
  have hfresh (v : pending) : row v ∉ Set.range old := by
    rw [hLabels]
    exact P.rows_fresh _ (hEntry v)
  have hColoursFresh (v : pending) (e : (G.induce pendingᶜ).edgeSet) :
      row v + old (parent v) ≠ edgeSum old e.val := by
    rw [hMatch]
    intro he
    apply P.columns_fresh _ (hEntry v)
    have hm : col v ∈ Set.range (fun e : (G.induce pendingᶜ).edgeSet => edgeSum old e.val) := ⟨e,he.symm⟩
    rwa [hOldColours] at hm
  obtain ⟨label,hInjLabel,hDistinct,hAgree,hNewAgree,hRange⟩ :=
    extend_injective_leaf_labelling pending parent hLeaf old hInj hOld row hRows hfresh
      (fun a b h => hCols (by simpa only [hMatch] using h)) hColoursFresh
  have hUsedLabels : (X : Set ℤ) ⊆ Set.range label := by
    rw [← hLabels]
    rintro x ⟨v,rfl⟩
    exact ⟨v.val,hAgree v⟩
  have hUsedRows (x : ℤ) (hx : x ∈ P.arrows.map Prod.fst) : x ∈ Set.range label := by
    obtain ⟨i, hi⟩ := List.mem_iff_get.mp hx
    let j : Fin P.arrows.length := ⟨i.val, by simpa using i.isLt⟩
    let v := index j
    have h : row v = x :=
      by simpa only [row,v,index.symm_apply_apply,List.get_eq_getElem,List.getElem_map,j] using hi
    exact ⟨v.val,(hNewAgree v).trans h⟩
  have hCovered : Set.MapsTo (edgeSum label) G.edgeSet (Set.range label) := by
    intro e he
    have h : edgeSum label e ∈ Set.range (fun e : G.edgeSet => edgeSum label e.val) := ⟨⟨e,he⟩,rfl⟩
    rw [hRange,hOldColours] at h
    rcases h with h | ⟨v,hv⟩
    · exact hUsedLabels (Finset.mem_erase.mp h).2
    · dsimp only at hv
      rw [hMatch] at hv
      have hc : col v ∈ P.arrows.map Prod.snd := List.mem_map.mpr ⟨(row v,col v),hEntry v,rfl⟩
      have hBal := P.balanced.mem_iff.mp (List.mem_cons_of_mem _ hc)
      rw [← hv]
      rcases List.mem_cons.mp hBal with h | h
      · exact hUsedLabels (h.symm ▸ hz)
      · exact hUsedRows _ h
  refine ⟨label,hInjLabel,hDistinct,hCovered,hAgree,?_⟩
  intro v
  by_cases hv : v ∈ pending
  · have h := (P.inside _ (hEntry ⟨v,hv⟩)).1
    rw [show label v = row ⟨v,hv⟩ from hNewAgree ⟨v,hv⟩]
    exact ⟨h.1,Int.lt_add_one_iff.mpr h.2⟩
  · have hOldMem : old ⟨v,hv⟩ ∈ X := by
      have h : old ⟨v,hv⟩ ∈ Set.range old := ⟨⟨v,hv⟩,rfl⟩
      rwa [hLabels] at h
    obtain ⟨hLo,hHi⟩ := hBounds _ hOldMem
    rw [show label v = old ⟨v,hv⟩ from hAgree ⟨v,hv⟩]
    have hBelow := P.below_nonnegative
    have hAbove := P.above_nonnegative
    change lo ≤ old ⟨v,hv⟩ at hLo
    change old ⟨v,hv⟩ ≤ hi at hHi
    change _ ≤ _ ∧ _ < _
    omega

private theorem count_old_labels [Finite V] (oldSites : Set V)
    (old : oldSites → ℤ) (hinj : Function.Injective old) {X : Finset ℤ}
    (hRange : Set.range old = (X : Set ℤ)) : Nat.card oldSites = X.card := by
  calc
    _ = Nat.card (Set.range old) := Nat.card_congr (Equiv.ofInjective old hinj)
    _ = _ := by rw [hRange]; exact Nat.card_eq_fintype_card.trans (Fintype.card_coe X)

/-- The compact manuscript's rotation lemma, directly on the graph and with
the exact original quota bound. The final zero shift leaves fill unused residues. -/
theorem rainbow_of_quota_rotations [Finite V] {n : ℕ} [NeZero n]
    (hCard : Nat.card V = n) (zeroLeaves : Set V) (hub : (zeroLeavesᶜ : Set V))
    (hZeroLeaves : ∀ v : zeroLeaves, IsLeafAt G v.val hub.val)
    (pending : Set (zeroLeavesᶜ : Set V))
    (parent : pending → (pendingᶜ : Set (zeroLeavesᶜ : Set V)))
    (hLeaf : ∀ v : pending, IsLeafAt (G.induce zeroLeavesᶜ) v.val (parent v).val)
    (hHubNotPending : hub ∉ pending)
    (old : (pendingᶜ : Set (zeroLeavesᶜ : Set V)) → ℤ)
    (hOldZero : old ⟨hub,hHubNotPending⟩ = 0) (hInj : Function.Injective old)
    (hOld : HasDistinctEdgeSums ((G.induce zeroLeavesᶜ).induce pendingᶜ) old)
    (keys : List pending) (hKeys : keys.Nodup) (hCover : ∀ v, v ∈ keys)
    {X : Finset ℤ} {z lo hi : ℤ} (hz : z ∈ X)
    (hLabels : Set.range old = (X : Set ℤ))
    (hOldColours : Set.range (fun e : ((G.induce zeroLeavesᶜ).induce pendingᶜ).edgeSet =>
      edgeSum old e.val) = (X.erase z : Set ℤ))
    (hBounds : ∀ x ∈ X, x ∈ Set.Icc lo hi)
    {B qPos : ℕ} (hB : 0 < B) (quotas : NegativeQuotas)
    (hQuotas : ∀ p ∈ quotas, 0 < p.1)
    (hFall : ∀ j : ℕ, 0 < j → z - (j : ℤ) * (B : ℤ) ∉ X)
    (hPerm : (quotaShifts B qPos quotas).Perm (keys.map (old ∘ parent)))
    (hGap : z - (quotaShifts B qPos quotas).sum < lo)
    (hHoles : hi - lo + 1 - (X.card : ℤ) + ((B : ℤ) - 1) *
      ((qPos - reservedPos B quotas : ℕ) : ℤ) ≤ (zeroLeaves.ncard : ℤ)) :
    ∃ label : V → ZMod n, IsRainbowBijection G label := by
  classical
  obtain ⟨packed,hPacked⟩ := quota_rotations hB hz hBounds hFall quotas hQuotas hGap
  let P := packed.permuteShifts hPerm
  obtain ⟨routed,hPartial,hColours,hUsed,hAgreement,hRoutedBounds⟩ :=
    extend_by_rotations pending parent hLeaf old hInj hOld keys hKeys hCover hz hLabels hOldColours hBounds P
  have hZero : routed hub = 0 := (hAgreement ⟨hub,hHubNotPending⟩).trans hOldZero
  have hOldCard := count_old_labels pendingᶜ old hInj hLabels
  let : Fintype pending := Fintype.ofFinite pending
  have hKeysCard : keys.length = Nat.card pending := by
    have hAll : keys.toFinset = Finset.univ := by ext v; simp [hCover v]
    rw [Nat.card_eq_fintype_card, ← Finset.card_univ, ← hAll, List.toFinset_card_of_nodup hKeys]
  have hSplit := Set.ncard_compl_add_ncard pending
  have hZeroSplit := Set.ncard_compl_add_ncard zeroLeaves
  change Nat.card (pendingᶜ : Set (zeroLeavesᶜ : Set V)) + Nat.card pending =
    Nat.card (zeroLeavesᶜ : Set V) at hSplit
  change Nat.card (zeroLeavesᶜ : Set V) + zeroLeaves.ncard = Nat.card V at hZeroSplit
  have hTotalCard : X.card + keys.length + zeroLeaves.ncard = n := by omega
  have hTotalCast : (X.card : ℤ) + (keys.length : ℤ) + (zeroLeaves.ncard : ℤ) = (n : ℤ) := by
    exact_mod_cast hTotalCard
  have hLength := hPerm.length_eq
  rw [List.length_map] at hLength
  have hLengthCast : ((quotaShifts B qPos quotas).length : ℤ) = (keys.length : ℤ) := by
    exact_mod_cast hLength
  have hWidth : hi + P.above + 1 - (lo - P.below) ≤ (n : ℤ) := by
    change hi + packed.above + 1 - (lo - packed.below) ≤ (n : ℤ)
    linarith
  have hSpan (u v : (zeroLeavesᶜ : Set V)) : (routed u - routed v).natAbs < n :=
    int_span_of_Ico (hRoutedBounds u) (hRoutedBounds v) hWidth
  obtain ⟨label,hLabel,_⟩ := rainbow_of_one_hub_integer_partial G hCard zeroLeaves hub hZeroLeaves
    routed hZero hPartial hColours hUsed hSpan
  exact ⟨label,hLabel⟩

end HarmoniousTrees.Compact
