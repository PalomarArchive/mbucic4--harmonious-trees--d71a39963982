module

public import HarmoniousTrees.ArrowAssignment
public import HarmoniousTrees.IntegerRoutePlacement
public import HarmoniousTrees.LeafMatching

@[expose] public section

/-! Attach the residual nonhub leaves after routing has left exactly one missing integer colour. -/

namespace HarmoniousTrees

open IntegerRoutes

variable {V : Type*} {G : SimpleGraph V}

theorem int_span_of_Ico {a b lo hi : ℤ} {n : ℕ} (ha : a ∈ Set.Ico lo hi)
    (hb : b ∈ Set.Ico lo hi) (hWidth : hi - lo ≤ n) : (a - b).natAbs < n := by
  have h : |a - b| < (n : ℤ) := abs_lt.mpr ⟨by have := ha.1; have := hb.2; omega,
    by have := ha.2; have := hb.1; omega⟩
  rw [← Int.natCast_natAbs, Int.ofNat_lt] at h
  exact h

/-- Complete the integer labelling away from the last hub using the cycle and path arrows. -/
theorem extend_by_residual_leaf_routes (pending : Set V) (parent : pending → (pendingᶜ : Set V))
    (hLeaf : ∀ v : pending, IsLeafAt G v.val (parent v).val)
    (old : (pendingᶜ : Set V) → ℤ) (hInj : Function.Injective old)
    (hOld : HasDistinctEdgeSums (G.induce pendingᶜ) old)
    (keys : List pending) (hKeys : keys.Nodup) (hCover : ∀ v, v ∈ keys)
    (endpoint A origin : ℤ) (hA : 0 ≤ A) (hEndpoint : endpoint ≤ 0) (hOrigin : endpoint < origin)
    (hOldBounds : ∀ v, old v ∈ Set.Ico (-A) origin)
    (hNoEndpoint : ∀ e : (G.induce pendingᶜ).edgeSet, edgeSum old e.val ≠ endpoint)
    (hOldSet : ∀ x, x ∈ Set.range old ↔ x = endpoint ∨
      x ∈ Set.range (fun e : (G.induce pendingᶜ).edgeSet => edgeSum old e.val))
    (hTotal : A < (keys.map (old ∘ parent)).sum)
    (hPos : ∀ v : pending, 0 < old (parent v) → A < old (parent v)) :
    ∃ label : V → ℤ, Function.Injective label ∧ HasDistinctEdgeSums G label ∧
      Set.MapsTo (edgeSum label) G.edgeSet (Set.range label) ∧
      (∀ v : (pendingᶜ : Set V), label v.val = old v) ∧
      ∀ v, label v ∈ Set.Ico (min (-A) (endpoint - extent (keys.map (old ∘ parent))))
        (origin + (2 * extent (keys.map (old ∘ parent)) + keys.length)) := by
  classical
  let shifts := keys.map (old ∘ parent)
  have hPositive (x : ℤ) (hx : x ∈ shifts) (h : 0 < x) : A < x := by
    obtain ⟨v, _, rfl⟩ := List.mem_map.mp hx
    exact hPos v h
  obtain ⟨arrows, hShifts, hRows, hCols, hBalance, hRowBounds, hColBounds⟩ :=
    place_routes shifts A endpoint origin hA hEndpoint hOrigin hTotal hPositive
  obtain ⟨index, hIndex⟩ := index_matching_arrows keys hKeys hCover (old ∘ parent) arrows hShifts.symm
  let row (v : pending) : ℤ := arrows[(index.symm v).val].1
  let col (v : pending) : ℤ := arrows[(index.symm v).val].2
  have hEntry (v : pending) : (row v, col v) ∈ arrows := List.getElem_mem _
  have hAssign (v : pending) : row v + old (parent v) = col v := by
    have h := hIndex (index.symm v)
    rw [index.apply_symm_apply] at h
    change col v - row v = old (parent v) at h
    omega
  have hRowInj : Function.Injective row := by
    intro u v h
    apply index.symm.injective
    apply Fin.ext
    apply (hRows.getElem_inj (hi := by simp) (hj := by simp)).mp
    simpa only [List.getElem_map] using h
  have hColInj : Function.Injective col := by
    intro u v h
    apply index.symm.injective
    apply Fin.ext
    apply (hCols.getElem_inj (hi := by simp) (hj := by simp)).mp
    simpa only [List.getElem_map] using h
  have hFresh (v : pending) : row v ∉ Set.range old := by
    rintro ⟨w, hw⟩
    have h := hOldBounds w
    rw [hw] at h
    rcases hRowBounds _ (hEntry v) with hr | hr
    · exact (not_lt_of_ge h.1) hr.2
    · exact (not_le_of_gt h.2) hr.1
  have hDisjoint (v : pending) (e : (G.induce pendingᶜ).edgeSet) :
      row v + old (parent v) ≠ edgeSum old e.val := by
    rw [hAssign]
    intro he
    rcases hColBounds _ (hEntry v) with hz | hr | hr
    · exact hNoEndpoint e (he.symm.trans hz)
    · obtain ⟨w, hw⟩ := (hOldSet _).mpr (Or.inr ⟨e, rfl⟩)
      have h := (hOldBounds w).1
      change -A ≤ old w at h
      change old w = edgeSum old e.val at hw
      rw [hw, ← he] at h
      exact (not_lt_of_ge h) hr.2
    · obtain ⟨w, hw⟩ := (hOldSet _).mpr (Or.inr ⟨e, rfl⟩)
      have h := (hOldBounds w).2
      change old w < origin at h
      change old w = edgeSum old e.val at hw
      rw [hw, ← he] at h
      exact (not_le_of_gt h) hr.1
  obtain ⟨label, hLabel, hColours, hOldValue, hNewValue, hUsed⟩ :=
    extend_injective_leaf_labelling pending parent hLeaf old hInj hOld row hRowInj hFresh
      (fun u v h => hColInj (by simpa only [hAssign] using h)) hDisjoint
  have hOldRange : Set.range old ⊆ Set.range label := by
    rintro x ⟨v, rfl⟩
    exact ⟨v.val, hOldValue v⟩
  have hRowsRange : ∀ x ∈ arrows.map Prod.fst, x ∈ Set.range label := by
    intro x hx
    obtain ⟨i, hi⟩ := List.mem_iff_get.mp hx
    let j : Fin arrows.length := ⟨i.val, by simpa using i.isLt⟩
    let v := index j
    have h : row v = x := by
      simpa only [row, v, index.symm_apply_apply, List.get_eq_getElem, List.getElem_map, j] using hi
    exact ⟨v.val, (hNewValue v).trans h⟩
  have hCovered : Set.MapsTo (edgeSum label) G.edgeSet (Set.range label) := by
    intro e he
    have h : edgeSum label e ∈ Set.range (fun e : G.edgeSet => edgeSum label e.val) := ⟨⟨e, he⟩, rfl⟩
    rw [hUsed] at h
    rcases h with h | ⟨v, hv⟩
    · exact hOldRange ((hOldSet _).mpr (Or.inr h))
    · dsimp only at hv
      rw [hAssign] at hv
      have hc : col v ∈ arrows.map Prod.snd := List.mem_map.mpr ⟨(row v, col v), hEntry v, rfl⟩
      have hd := hBalance.mem_iff.mp (List.mem_cons_of_mem _ hc)
      rw [← hv]
      rcases List.mem_cons.mp hd with heq | hmem
      · exact hOldRange ((hOldSet _).mpr (Or.inl heq))
      · exact hRowsRange _ hmem
  refine ⟨label, hLabel, hColours, hCovered, hOldValue, ?_⟩
  intro v
  have hE := extent_nonneg (keys.map (old ∘ parent))
  have hEndOld : -A ≤ endpoint := by
    obtain ⟨w, hw⟩ := (hOldSet endpoint).mpr (Or.inl rfl)
    exact hw ▸ (hOldBounds w).1
  by_cases hv : v ∈ pending
  · have h := hRowBounds _ (hEntry ⟨v, hv⟩)
    rw [show label v = row ⟨v, hv⟩ from hNewValue ⟨v, hv⟩]
    rcases h with hl | hr
    · exact ⟨(min_le_right _ _).trans hl.1, hl.2.trans_le (by omega)⟩
    · exact ⟨(min_le_right _ _).trans (by dsimp [shifts]; omega : endpoint - extent shifts ≤ origin) |>.trans hr.1,
        by simpa [shifts] using hr.2⟩
  · have h := hOldBounds ⟨v, hv⟩
    rw [show label v = old ⟨v, hv⟩ from hOldValue ⟨v, hv⟩]
    exact ⟨(min_le_left _ _).trans h.1, h.2.trans_le (by have hE' := extent_nonneg (keys.map (old ∘ parent)); omega)⟩

theorem extent_le_of_shift_bound (shifts : List ℤ) (B : ℤ) (h : ∀ x ∈ shifts, |x| ≤ B) :
    extent shifts ≤ B * shifts.length := by
  induction shifts with
  | nil => simp [extent]
  | cons x tail ih =>
    have hTail := ih (fun y hy => h y (List.mem_cons_of_mem _ hy))
    have hHead := h x List.mem_cons_self
    change |x| + extent tail ≤ B * ((tail.length + 1 : ℕ) : ℤ)
    rw [Nat.cast_add, Nat.cast_one, mul_add, mul_one]
    omega

/-- Route the remaining nonhub leaves within the available cyclic span and then fill the hub. -/
theorem rainbow_after_residual_leaf_routes [Finite V] {n : ℕ} [NeZero n]
    (hCard : Nat.card V = n) (hubLeaves : Set V) (hub : (hubLeavesᶜ : Set V))
    (hHubLeaves : ∀ v : hubLeaves, IsLeafAt G v.val hub.val)
    (pending : Set (hubLeavesᶜ : Set V))
    (parent : pending → (pendingᶜ : Set (hubLeavesᶜ : Set V)))
    (hLeaf : ∀ v : pending, IsLeafAt (G.induce hubLeavesᶜ) v.val (parent v).val)
    (hHubNotPending : hub ∉ pending)
    (old : (pendingᶜ : Set (hubLeavesᶜ : Set V)) → ℤ)
    (hOldZero : old ⟨hub, hHubNotPending⟩ = 0) (hInj : Function.Injective old)
    (hOld : HasDistinctEdgeSums ((G.induce hubLeavesᶜ).induce pendingᶜ) old)
    (keys : List pending) (hKeys : keys.Nodup) (hCover : ∀ v, v ∈ keys)
    (endpoint A B origin : ℤ) (hA : 0 ≤ A) (hEndpoint : endpoint ≤ 0) (hOrigin : endpoint < origin)
    (hOldBounds : ∀ v, old v ∈ Set.Ico (-A) origin)
    (hNoEndpoint : ∀ e : ((G.induce hubLeavesᶜ).induce pendingᶜ).edgeSet, edgeSum old e.val ≠ endpoint)
    (hOldSet : ∀ x, x ∈ Set.range old ↔ x = endpoint ∨
      x ∈ Set.range (fun e : ((G.induce hubLeavesᶜ).induce pendingᶜ).edgeSet => edgeSum old e.val))
    (hTotal : A < (keys.map (old ∘ parent)).sum) (hShift : ∀ v : pending, |old (parent v)| ≤ B)
    (hPos : ∀ v : pending, 0 < old (parent v) → A < old (parent v))
    (hWidth : origin + A + (3 * B + 1) * keys.length ≤ (n : ℤ)) :
    ∃ label : V → ZMod n, IsRainbowBijection G label := by
  obtain ⟨routed, hPartial, hColours, hUsed, hAgreement, hBounds⟩ := extend_by_residual_leaf_routes
    pending parent hLeaf old hInj hOld keys hKeys hCover endpoint A origin hA hEndpoint hOrigin hOldBounds
    hNoEndpoint hOldSet hTotal hPos
  have hZero : routed hub = 0 := (hAgreement ⟨hub, hHubNotPending⟩).trans hOldZero
  let shifts := keys.map (old ∘ parent)
  have hExtent := extent_le_of_shift_bound shifts B (fun x hx => by
    obtain ⟨v, _, rfl⟩ := List.mem_map.mp hx
    exact hShift v)
  have hE : extent shifts ≤ B * keys.length := by simpa [shifts] using hExtent
  have hNonneg := extent_nonneg shifts
  have hLower : -A ≤ endpoint := by
    obtain ⟨w, hw⟩ := (hOldSet endpoint).mpr (Or.inl rfl)
    exact hw ▸ (hOldBounds w).1
  have hLo : -A - extent shifts ≤ min (-A) (endpoint - extent shifts) :=
    le_min (by omega) (by omega)
  have hWidth' : origin + (2 * extent shifts + keys.length) -
      min (-A) (endpoint - extent shifts) ≤ (n : ℤ) := by
    have hM := mul_le_mul_of_nonneg_left hE (by norm_num : (0 : ℤ) ≤ 3)
    rw [add_mul, one_mul, mul_assoc] at hWidth
    omega
  have hSpan (u v : (hubLeavesᶜ : Set V)) : (routed u - routed v).natAbs < n :=
    int_span_of_Ico (hBounds u) (hBounds v) hWidth'
  obtain ⟨label, hLabel, _⟩ := rainbow_of_one_hub_integer_partial G hCard hubLeaves hub hHubLeaves
    routed hZero hPartial hColours hUsed hSpan
  exact ⟨label, hLabel⟩

end HarmoniousTrees
