module

public import HarmoniousTrees.IntegerRoutes
public import Mathlib.Data.List.FinRange

@[expose] public section

/-! Place disjoint integer cycles and a final path, with bounds in terms of total shift magnitude. -/

namespace HarmoniousTrees.IntegerRoutes

def extent (xs : List ℤ) : ℤ := (xs.map abs).sum

theorem extent_nonneg (xs : List ℤ) : 0 ≤ extent xs :=
  List.sum_nonneg (fun _ hx => by obtain ⟨a, _, rfl⟩ := List.mem_map.mp hx; exact abs_nonneg a)

theorem abs_prefixSum_le (xs : List ℤ) (i : ℕ) : |prefixSum xs i| ≤ extent xs := by
  induction xs generalizing i with
  | nil => simp [prefixSum, extent]
  | cons x xs ih =>
    cases i with
    | zero => simpa [prefixSum] using extent_nonneg (x :: xs)
    | succ i =>
      change |x + prefixSum xs i| ≤ |x| + extent xs
      exact (abs_add_le _ _).trans (by have h := ih i; omega)

/-- Use each shift once, ordered from the end of the path back to its start. -/
def arrows (endpoint : ℤ) (xs : List ℤ) : List (ℤ × ℤ) :=
  List.ofFn (fun i => (row endpoint xs i, column endpoint xs i))

@[simp] theorem arrowRows (endpoint : ℤ) (xs : List ℤ) :
    (arrows endpoint xs).map Prod.fst = List.ofFn (row endpoint xs) := by
  rw [arrows, List.map_ofFn]
  rfl

@[simp] theorem arrowColumns (endpoint : ℤ) (xs : List ℤ) :
    (arrows endpoint xs).map Prod.snd = List.ofFn (column endpoint xs) := by
  rw [arrows, List.map_ofFn]
  rfl

@[simp] theorem arrowShifts (endpoint : ℤ) (xs : List ℤ) :
    (arrows endpoint xs).map (fun e => e.2 - e.1) = xs := by
  rw [arrows, List.map_ofFn]
  calc
    _ = List.ofFn (fun i : Fin xs.length => xs[i.val]) := by
      apply congrArg List.ofFn
      funext i
      change column endpoint xs i - row endpoint xs i = xs[i.val]
      rw [← row_add_shift endpoint xs i]
      abel
    _ = xs := List.ofFn_getElem

theorem arrows_inside (endpoint : ℤ) (xs : List ℤ) (a : ℤ × ℤ) (ha : a ∈ arrows endpoint xs) :
    a.1 ∈ Set.Icc (endpoint - extent xs) (endpoint + extent xs) ∧
      a.2 ∈ Set.Icc (endpoint - extent xs) (endpoint + extent xs) := by
  obtain ⟨i, rfl⟩ := List.mem_ofFn.mp ha
  obtain ⟨h₁, h₂⟩ := abs_le.mp (abs_prefixSum_le xs (i.val + 1))
  obtain ⟨h₃, h₄⟩ := abs_le.mp (abs_prefixSum_le xs i.val)
  change (_ ≤ endpoint - prefixSum xs (i.val + 1) ∧ endpoint - prefixSum xs (i.val + 1) ≤ _) ∧
    (_ ≤ endpoint - prefixSum xs i.val ∧ endpoint - prefixSum xs i.val ≤ _)
  omega

theorem pathRows_nodup (endpoint : ℤ) (xs : List ℤ) (h : HasNoZeroSubmultiset (xs : Multiset ℤ)) :
    ((arrows endpoint xs).map Prod.fst).Nodup := by
  rw [arrowRows]
  apply List.nodup_ofFn_ofInjective
  intro i j he
  have hp : prefixSum xs (i.val + 1) = prefixSum xs (j.val + 1) := sub_right_inj.mp he
  have hn := prefix_injective_of_no_zero_sum xs h (show i.val + 1 ≤ xs.length from i.isLt)
    (show j.val + 1 ≤ xs.length from j.isLt) hp
  exact Fin.ext (Nat.add_right_cancel hn)

theorem pathColumns_nodup (endpoint : ℤ) (xs : List ℤ) (h : HasNoZeroSubmultiset (xs : Multiset ℤ)) :
    ((arrows endpoint xs).map Prod.snd).Nodup := by
  rw [arrowColumns]
  apply List.nodup_ofFn_ofInjective
  intro i j he
  exact Fin.ext (prefix_injective_of_no_zero_sum xs h i.isLt.le j.isLt.le (sub_right_inj.mp he))

def cycleWidth (cycles : List (List ℤ)) : ℤ := (cycles.map (fun xs => 2 * extent xs + 1)).sum

theorem cycleWidth_nonneg (cycles : List (List ℤ)) : 0 ≤ cycleWidth cycles := by
  apply List.sum_nonneg
  intro w hw
  obtain ⟨xs, _, rfl⟩ := List.mem_map.mp hw
  have h := extent_nonneg xs
  omega

/-- Put minimal zero-sum cycles in separate intervals, spending at most two times their
combined shift magnitude plus one position per cycle. -/
theorem place_cycles (origin : ℤ) (cycles : List (List ℤ))
    (hMin : ∀ xs ∈ cycles, IsMinimalZeroSum (xs : Multiset ℤ)) :
    ∃ out : List (ℤ × ℤ), (out.map (fun e => e.2 - e.1)) = cycles.flatten ∧
      (out.map Prod.fst).Nodup ∧ (out.map Prod.snd).Nodup ∧ (out.map Prod.fst).Perm (out.map Prod.snd) ∧
      ∀ a ∈ out, a.1 ∈ Set.Ico origin (origin + cycleWidth cycles) ∧
        a.2 ∈ Set.Ico origin (origin + cycleWidth cycles) := by
  induction cycles generalizing origin with
  | nil => exact ⟨[], rfl, List.nodup_nil, List.nodup_nil, .nil, fun _ h => (List.not_mem_nil h).elim⟩
  | cons xs cycles ih =>
    let next := origin + (2 * extent xs + 1)
    let head := arrows (origin + extent xs) xs
    obtain ⟨tail, hTailShift, hTailRows, hTailCols, hTailPerm, hTail⟩ :=
      ih next (fun ls hs => hMin _ (List.mem_cons_of_mem _ hs))
    obtain ⟨hHeadRows, hHeadCols, hHeadPerm⟩ := cycle (origin + extent xs) xs (hMin xs List.mem_cons_self)
    have hBoundary : origin + cycleWidth (xs :: cycles) = next + cycleWidth cycles := by
      simp [cycleWidth, next, add_assoc]
    have hHead (a : ℤ × ℤ) (ha : a ∈ head) : a.1 ∈ Set.Ico origin next ∧ a.2 ∈ Set.Ico origin next := by
      obtain ⟨⟨h₁,h₂⟩, ⟨h₃,h₄⟩⟩ := arrows_inside (origin + extent xs) xs a ha
      change (_ ≤ _ ∧ _ < _) ∧ (_ ≤ _ ∧ _ < _)
      unfold next
      omega
    have hNo {pick : ℤ × ℤ → ℤ} (h₁ : (head.map pick).Nodup) (h₂ : (tail.map pick).Nodup)
        (hp : ∀ a, pick a = a.1 ∨ pick a = a.2) : ((head ++ tail).map pick).Nodup := by
      rw [List.map_append]
      refine List.nodup_append.mpr ⟨h₁, h₂, ?_⟩
      intro a ha b hb
      obtain ⟨x, hx, rfl⟩ := List.mem_map.mp ha
      obtain ⟨y, hy, rfl⟩ := List.mem_map.mp hb
      have hx' := hHead x hx
      have hy' := hTail y hy
      have hi : pick x < next := (hp x).elim (fun h => h.symm ▸ hx'.1.2) (fun h => h.symm ▸ hx'.2.2)
      have hj : next ≤ pick y := (hp y).elim (fun h => h.symm ▸ hy'.1.1) (fun h => h.symm ▸ hy'.2.1)
      exact ne_of_lt (hi.trans_le hj)
    refine ⟨head ++ tail, ?_, ?_, ?_, ?_, ?_⟩
    · simp [head, List.map_append, hTailShift]
    · exact hNo (by simpa [head] using hHeadRows) hTailRows (fun _ => Or.inl rfl)
    · exact hNo (by simpa [head] using hHeadCols) hTailCols (fun _ => Or.inr rfl)
    · rw [List.map_append, List.map_append, show head.map Prod.fst = _ from arrowRows _ _,
        show head.map Prod.snd = _ from arrowColumns _ _]
      exact hHeadPerm.append hTailPerm
    · intro a ha
      rw [hBoundary]
      have hNext : origin ≤ next := by have h := extent_nonneg xs; dsimp [next]; omega
      have hWidth := cycleWidth_nonneg cycles
      rcases List.mem_append.mp ha with h | h
      · obtain ⟨h₁, h₂⟩ := hHead a h
        exact ⟨⟨h₁.1, h₁.2.trans_le (le_add_of_nonneg_right hWidth)⟩,
          ⟨h₂.1, h₂.2.trans_le (le_add_of_nonneg_right hWidth)⟩⟩
      · obtain ⟨h₁,h₂⟩ := hTail a h
        exact ⟨⟨hNext.trans h₁.1, h₁.2⟩, ⟨hNext.trans h₂.1, h₂.2⟩⟩

private theorem extent_append (xs ys : List ℤ) : extent (xs ++ ys) = extent xs + extent ys := by
  simp [extent]

private theorem cycleWidth_le (cycles : List (List ℤ)) (hMin : ∀ xs ∈ cycles, IsMinimalZeroSum (xs : Multiset ℤ)) :
    cycleWidth cycles ≤ 2 * extent cycles.flatten + cycles.flatten.length := by
  induction cycles with
  | nil => simp [cycleWidth, extent]
  | cons xs cycles ih =>
    have hTail := ih (fun ys hy => hMin ys (List.mem_cons_of_mem _ hy))
    have hHead : 1 ≤ xs.length := by
      have h := (hMin xs List.mem_cons_self).1
      cases xs with
      | nil => exact (h rfl).elim
      | cons a as => simp
    simp only [cycleWidth, List.map_cons, List.sum_cons, List.flatten_cons, extent_append,
      List.length_append, Nat.cast_add] at hTail ⊢
    omega

private theorem flatten_toList (cycles : List (Multiset ℤ)) :
    (((cycles.map Multiset.toList).flatten : List ℤ) : Multiset ℤ) = cycles.sum := by
  induction cycles with
  | nil => rfl
  | cons x xs ih =>
    change (x.toList : Multiset ℤ) + (((xs.map Multiset.toList).flatten : List ℤ) : Multiset ℤ) = x + xs.sum
    rw [Multiset.coe_toList, ih]

/-- Place all shifts in cycles to the right or a single path below the left boundary. The
path supplies the missing column at `endpoint`, and its start becomes the new missing column. -/
theorem place_routes (xs : List ℤ) (A endpoint origin : ℤ) (hA : 0 ≤ A) (hEndpoint : endpoint ≤ 0)
    (hOrigin : endpoint < origin) (hTotal : A < xs.sum)
    (hPositive : ∀ x ∈ xs, 0 < x → A < x) :
    ∃ out : List (ℤ × ℤ), (out.map (fun e => e.2 - e.1)).Perm xs ∧
      (out.map Prod.fst).Nodup ∧ (out.map Prod.snd).Nodup ∧
      ((endpoint - xs.sum) :: out.map Prod.snd).Perm (endpoint :: out.map Prod.fst) ∧
      (∀ a ∈ out, a.1 ∈ Set.Ico (endpoint - extent xs) (-A) ∨
        a.1 ∈ Set.Ico origin (origin + (2 * extent xs + xs.length))) ∧
      (∀ a ∈ out, a.2 = endpoint ∨ a.2 ∈ Set.Ico (endpoint - extent xs) (-A) ∨
        a.2 ∈ Set.Ico origin (origin + (2 * extent xs + xs.length))) := by
  classical
  obtain ⟨parts, rest, hPart, hParts, hRest⟩ := factor_into_cycles (xs : Multiset ℤ)
  let cycles := parts.map Multiset.toList
  let pos := rest.toList.filter (fun x => decide (0 < x))
  let neg := rest.toList.filter (fun x => !(decide (0 < x)))
  let path := pos ++ neg
  have hRestPerm : path.Perm rest.toList := List.filter_append_perm _ _
  have hRestEq : (path : Multiset ℤ) = rest := (Multiset.coe_eq_coe.mpr hRestPerm).trans (Multiset.coe_toList _)
  have hCombined : (cycles.flatten ++ path).Perm xs := by
    apply Multiset.coe_eq_coe.mp
    change (cycles.flatten : Multiset ℤ) + (path : Multiset ℤ) = _
    rw [show (cycles.flatten : Multiset ℤ) = parts.sum from flatten_toList parts, hRestEq, hPart]
  have hPathSum : path.sum = xs.sum := by
    have h := cycle_factor_preserves_sum parts rest (xs : Multiset ℤ) hPart hParts
    rw [← hRestEq] at h
    exact h
  have hPathFree : HasNoZeroSubmultiset (path : Multiset ℤ) := hRestEq ▸ hRest
  have hCycles : ∀ ys ∈ cycles, IsMinimalZeroSum (ys : Multiset ℤ) := by
    intro ys hy
    obtain ⟨s, hs, rfl⟩ := List.mem_map.mp hy
    rw [Multiset.coe_toList]
    exact hParts s hs
  have hBoundExt : extent cycles.flatten + extent path = extent xs := by
    rw [← extent_append]
    exact (hCombined.map abs).sum_eq
  have hPathExtent : extent path ≤ extent xs := by
    have h := extent_nonneg cycles.flatten
    omega
  have hCyclesExtent : extent cycles.flatten ≤ extent xs := by
    have h := extent_nonneg path
    omega
  have hCycleLength : cycles.flatten.length ≤ xs.length := by
    have h := hCombined.length_eq
    rw [List.length_append] at h
    omega
  have hWidth : cycleWidth cycles ≤ 2 * extent xs + xs.length := by
    have h := cycleWidth_le cycles hCycles
    omega
  have hPathGt (i : ℕ) (hi : 0 < i) : A < prefixSum path i := by
    apply prefix_gt_of_positives_first pos neg A hA ?_ ?_ (hPathSum.symm ▸ hTotal) hi
    · intro x hx
      have hpos : 0 < x := of_decide_eq_true (List.mem_filter.mp hx).2
      have hInRest : x ∈ rest := Multiset.mem_toList.mp (List.mem_filter.mp hx).1
      have hSub : rest ≤ (xs : Multiset ℤ) := by rw [← hPart]; exact le_add_self
      exact hPositive x (Multiset.mem_of_le hSub hInRest) hpos
    · intro x hx
      have h := (List.mem_filter.mp hx).2
      exact le_of_not_gt (by simpa using h)
  obtain ⟨loops, hShifts, hRows, hCols, hBalance, hLoop⟩ := place_cycles origin cycles hCycles
  let chain := arrows endpoint path
  have hChain (a : ℤ × ℤ) (ha : a ∈ chain) :
      (a.1 ∈ Set.Ico (endpoint - extent xs) (-A)) ∧
        (a.2 = endpoint ∨ a.2 ∈ Set.Ico (endpoint - extent xs) (-A)) := by
    obtain ⟨i, rfl⟩ := List.mem_ofFn.mp ha
    have hp := hPathGt (i.val + 1) (Nat.succ_pos _)
    have h₁ := (abs_le.mp (abs_prefixSum_le path (i.val + 1))).2
    have h₂ := (abs_le.mp (abs_prefixSum_le path i.val)).2
    change (endpoint - extent xs ≤ endpoint - prefixSum path (i.val + 1) ∧
      endpoint - prefixSum path (i.val + 1) < -A) ∧
      (endpoint - prefixSum path i.val = endpoint ∨
        (endpoint - extent xs ≤ endpoint - prefixSum path i.val ∧ endpoint - prefixSum path i.val < -A))
    refine ⟨⟨by omega, by omega⟩, ?_⟩
    by_cases hi : i.val = 0
    · exact Or.inl (by simp [prefixSum, hi])
    · have hpi := hPathGt _ (Nat.pos_of_ne_zero hi)
      exact Or.inr ⟨by omega, by omega⟩
  have hPathBound (a : ℤ × ℤ) (ha : a ∈ chain) : a.1 ≤ endpoint ∧ a.2 ≤ endpoint := by
    obtain ⟨i, rfl⟩ := List.mem_ofFn.mp ha
    have h₁ := hPathGt (i.val + 1) (Nat.succ_pos _)
    change endpoint - prefixSum path (i.val + 1) ≤ endpoint ∧ endpoint - prefixSum path i.val ≤ endpoint
    refine ⟨by omega, ?_⟩
    by_cases hi : i.val = 0
    · simp [prefixSum, hi]
    · have h₂ := hPathGt _ (Nat.pos_of_ne_zero hi)
      omega
  have hNodup {pick : ℤ × ℤ → ℤ} (hLoops : (loops.map pick).Nodup) (hChainNo : (chain.map pick).Nodup)
      (hp : ∀ a, pick a = a.1 ∨ pick a = a.2) : ((loops ++ chain).map pick).Nodup := by
    rw [List.map_append]
    refine List.nodup_append.mpr ⟨hLoops, hChainNo, ?_⟩
    intro a ha b hb
    obtain ⟨l, hl, rfl⟩ := List.mem_map.mp ha
    obtain ⟨r, hr, rfl⟩ := List.mem_map.mp hb
    have hL := (hp l).elim (fun h => h.symm ▸ (hLoop l hl).1.1) (fun h => h.symm ▸ (hLoop l hl).2.1)
    have hR := (hp r).elim (fun h => h.symm ▸ (hPathBound r hr).1) (fun h => h.symm ▸ (hPathBound r hr).2)
    exact ne_of_gt ((hR.trans_lt hOrigin).trans_le hL)
  refine ⟨loops ++ chain, ?_, ?_, ?_, ?_, ?_, ?_⟩
  · simpa only [List.map_append, hShifts, chain, arrowShifts] using hCombined
  · exact hNodup hRows (pathRows_nodup endpoint path hPathFree) (fun _ => Or.inl rfl)
  · exact hNodup hCols (pathColumns_nodup endpoint path hPathFree) (fun _ => Or.inr rfl)
  · have h := path_endpoints endpoint path
    have h' := (hBalance.symm.append h)
    simp only [List.map_append, ← hPathSum, chain, arrowColumns, arrowRows]
    refine List.perm_middle.symm.trans (h'.trans List.perm_middle)
  · intro a ha
    rcases List.mem_append.mp ha with hl | hc
    · have h := (hLoop a hl).1
      exact Or.inr ⟨h.1, h.2.trans_le (by omega)⟩
    · exact Or.inl (hChain a hc).1
  · intro a ha
    rcases List.mem_append.mp ha with hl | hc
    · have h := (hLoop a hl).2
      exact Or.inr (Or.inr ⟨h.1, h.2.trans_le (by omega)⟩)
    · exact (hChain a hc).2.imp_right Or.inl

end HarmoniousTrees.IntegerRoutes
