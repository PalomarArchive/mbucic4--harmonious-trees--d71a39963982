module

public import Mathlib.Algebra.BigOperators.Group.Multiset.Basic
public import Mathlib.Algebra.Order.BigOperators.Group.List
public import Mathlib.Data.Multiset.Basic
public import Mathlib.Tactic

@[expose] public section

/-! Separate an integer route into zero-sum cycles and a path with distinct prefix sums. -/

namespace HarmoniousTrees.IntegerRoutes

def HasNoZeroSubmultiset (s : Multiset ℤ) : Prop :=
  ∀ t ≤ s, t ≠ 0 → t.sum ≠ 0

def IsMinimalZeroSum (s : Multiset ℤ) : Prop :=
  s ≠ 0 ∧ s.sum = 0 ∧ ∀ t < s, t ≠ 0 → t.sum ≠ 0

/-- Within any nonempty zero-sum multiset there is one of minimum cardinality. -/
theorem exists_minimal_zero_sum {s : Multiset ℤ} (hne : s ≠ 0) (hsum : s.sum = 0) :
    ∃ t ≤ s, IsMinimalZeroSum t := by
  classical
  have h : ∃ n : ℕ, ∃ t ≤ s, t ≠ 0 ∧ t.sum = 0 ∧ t.card = n := ⟨s.card, s, le_rfl, hne, hsum, rfl⟩
  obtain ⟨t, ht, htn, hts, hc⟩ := Nat.find_spec h
  refine ⟨t, ht, htn, hts, fun u hu hun hus => ?_⟩
  have hm := Nat.find_min' h (show ∃ v ≤ s, v ≠ 0 ∧ v.sum = 0 ∧ v.card = u.card from
    ⟨u, hu.le.trans ht, hun, hus, rfl⟩)
  have hn := Multiset.card_lt_card hu
  omega

/-- Split off minimal zero-sum submultisets until the remainder has no nonempty zero sum. -/
theorem factor_into_cycles (s : Multiset ℤ) :
    ∃ cycles : List (Multiset ℤ), ∃ rest : Multiset ℤ,
      cycles.sum + rest = s ∧ (∀ c ∈ cycles, IsMinimalZeroSum c) ∧ HasNoZeroSubmultiset rest := by
  classical
  have go (n : ℕ) : ∀ s : Multiset ℤ, s.card = n →
      ∃ cycles : List (Multiset ℤ), ∃ rest : Multiset ℤ,
        cycles.sum + rest = s ∧ (∀ c ∈ cycles, IsMinimalZeroSum c) ∧ HasNoZeroSubmultiset rest := by
    induction n using Nat.strong_induction_on with
    | ind n ih =>
      intro s hn
      by_cases h : HasNoZeroSubmultiset s
      · exact ⟨[], s, by simp, fun c hc => (List.not_mem_nil hc).elim, h⟩
      · simp only [HasNoZeroSubmultiset, not_forall, not_not] at h
        obtain ⟨t, ht, hne, hsum⟩ := h
        obtain ⟨c, hct, hc⟩ := exists_minimal_zero_sum hne hsum
        obtain ⟨u, hu⟩ := exists_add_of_le (hct.trans ht)
        have hCard : u.card < n := by
          have hPos := Multiset.card_pos.mpr hc.1
          rw [hu, Multiset.card_add] at hn
          omega
        obtain ⟨cycles, rest, hPart, hCycles, hRest⟩ := ih u.card hCard u rfl
        refine ⟨c :: cycles, rest, ?_, ?_, hRest⟩
        · rw [List.sum_cons, add_assoc, hPart, hu]
        · intro x hx
          exact (List.mem_cons.mp hx).elim (fun he => he ▸ hc) (hCycles x)
  exact go s.card s rfl

theorem cycle_factor_preserves_sum (cycles : List (Multiset ℤ)) (rest s : Multiset ℤ)
    (hPart : cycles.sum + rest = s) (hCycles : ∀ c ∈ cycles, IsMinimalZeroSum c) : rest.sum = s.sum := by
  have hZero : cycles.sum.sum = 0 := by
    clear hPart
    induction cycles with
    | nil => rfl
    | cons c cs ih =>
      rw [List.sum_cons, Multiset.sum_add, (hCycles c List.mem_cons_self).2.1,
        ih (fun d hd => hCycles d (List.mem_cons_of_mem _ hd)), add_zero]
  rw [← hPart, Multiset.sum_add, hZero, zero_add]

def prefixSum (xs : List ℤ) (i : ℕ) : ℤ := (xs.take i).sum

theorem prefix_difference (xs : List ℤ) {i j : ℕ} (hij : i ≤ j) :
    prefixSum xs j - prefixSum xs i = ((xs.drop i).take (j - i)).sum := by
  have h := List.take_append_drop i (xs.take j)
  rw [List.take_take, Nat.min_eq_left hij, List.drop_take] at h
  unfold prefixSum
  rw [← h, List.sum_append]
  abel

private theorem prefix_slice_nonempty (xs : List ℤ) {i j : ℕ} (hij : i < j) (hj : j ≤ xs.length) :
    (((xs.drop i).take (j - i) : List ℤ) : Multiset ℤ) ≠ 0 := by
  intro h
  have hc := congrArg Multiset.card h
  simp [List.length_take, List.length_drop, Nat.min_eq_left (Nat.sub_le_sub_right hj _),
    Nat.sub_ne_zero_of_lt hij] at hc

private theorem prefix_slice_le (xs : List ℤ) (i j : ℕ) :
    (((xs.drop i).take (j - i) : List ℤ) : Multiset ℤ) ≤ (xs : Multiset ℤ) :=
  Multiset.coe_le.mpr ((List.take_sublist _ _).trans (List.drop_sublist _ _)).subperm

/-- With no zero-sum submultiset, even the final prefix differs from all earlier prefixes. -/
theorem prefix_injective_of_no_zero_sum (xs : List ℤ) (hZero : HasNoZeroSubmultiset (xs : Multiset ℤ)) :
    Set.InjOn (prefixSum xs) (Set.Iic xs.length) := by
  intro i hi j hj hEq
  have step (a b : ℕ) (hab : a < b) (hb : b ≤ xs.length) (he : prefixSum xs a = prefixSum xs b) : False := by
    have hne := prefix_slice_nonempty xs hab hb
    apply hZero _ (prefix_slice_le xs a b) hne
    have h := prefix_difference xs hab.le
    rwa [he, sub_self, eq_comm] at h
  rcases lt_trichotomy i j with h | rfl | h
  · exact (step i j h hj hEq).elim
  · rfl
  · exact (step j i h hi hEq.symm).elim

/-- A minimal zero sum gives a cycle with no repeated vertex before it returns to the start. -/
theorem prefix_injective_of_minimal_zero_sum (xs : List ℤ) (hZero : IsMinimalZeroSum (xs : Multiset ℤ)) :
    Set.InjOn (prefixSum xs) (Set.Iio xs.length) := by
  intro i hi j hj hEq
  have step (a b : ℕ) (hab : a < b) (hb : b < xs.length) (he : prefixSum xs a = prefixSum xs b) : False := by
    have hne := prefix_slice_nonempty xs hab hb.le
    have hsLt : (((xs.drop a).take (b - a) : List ℤ) : Multiset ℤ) < (xs : Multiset ℤ) := by
      refine lt_of_le_of_ne (prefix_slice_le xs a b) (fun h => ?_)
      have hc := congrArg Multiset.card h
      simp only [Multiset.coe_card, List.length_take] at hc
      have hm := Nat.min_le_left (b - a) (xs.drop a).length
      omega
    apply hZero.2.2 _ hsLt hne
    have h := prefix_difference xs hab.le
    rwa [he, sub_self, eq_comm] at h
  rcases lt_trichotomy i j with h | rfl | h
  · exact (step i j h hj hEq).elim
  · rfl
  · exact (step j i h hi hEq.symm).elim

private theorem list_sum_nonpos {xs : List ℤ} (h : ∀ x ∈ xs, x ≤ 0) : xs.sum ≤ 0 := by
  induction xs with
  | nil => simp
  | cons x xs ih =>
    exact add_nonpos (h _ List.mem_cons_self) (ih fun y hy => h y (List.mem_cons_of_mem _ hy))

/-- If the positive shifts precede the nonpositive ones and are each larger than the boundary,
every nonempty prefix is larger than the boundary whenever the total is. -/
theorem prefix_gt_of_positives_first (pos neg : List ℤ) (A : ℤ) (hA : 0 ≤ A)
    (hPos : ∀ x ∈ pos, A < x) (hNeg : ∀ x ∈ neg, x ≤ 0) (hTotal : A < (pos ++ neg).sum)
    {i : ℕ} (hi : 0 < i) : A < prefixSum (pos ++ neg) i := by
  by_cases hSmall : i ≤ pos.length
  · rw [prefixSum, List.take_append_of_le_length hSmall]
    have hNonempty : pos.take i ≠ [] := by
      intro h
      have hh := congrArg List.length h
      simp [List.length_take, Nat.min_eq_left hSmall, Nat.ne_of_gt hi] at hh
    obtain ⟨x, xs, hxs⟩ := List.exists_cons_of_ne_nil hNonempty
    have hx : A < x := hPos x (List.mem_of_mem_take (hxs.symm ▸ List.mem_cons_self))
    have hTail : 0 ≤ xs.sum := List.sum_nonneg (fun y hy => hA.trans <| le_of_lt <|
      hPos y (List.mem_of_mem_take (hxs.symm ▸ List.mem_cons_of_mem _ hy)))
    rw [hxs, List.sum_cons]
    exact hx.trans_le (le_add_of_nonneg_right hTail)
  · have hDrop : ((pos ++ neg).drop i).sum ≤ 0 := by
      apply list_sum_nonpos
      rw [List.drop_append, List.drop_eq_nil_of_le (Nat.le_of_not_ge hSmall), List.nil_append]
      exact fun x hx => hNeg x (List.mem_of_mem_drop hx)
    have hSplit := congrArg List.sum (List.take_append_drop i (pos ++ neg))
    rw [List.sum_append] at hSplit
    unfold prefixSum
    omega

theorem prefixSum_succ (xs : List ℤ) (i : Fin xs.length) :
    prefixSum xs (i.val + 1) = prefixSum xs i.val + xs[i.val] := by
  rw [prefixSum, List.take_succ_eq_append_getElem i.isLt, List.sum_append, List.sum_singleton]
  rfl

/-- Row of the arrow that uses the shift at position `i`. The route ends at `endpoint`. -/
def row (endpoint : ℤ) (xs : List ℤ) (i : Fin xs.length) : ℤ := endpoint - prefixSum xs (i.val + 1)

/-- Column of the arrow that uses the shift at position `i`. -/
def column (endpoint : ℤ) (xs : List ℤ) (i : Fin xs.length) : ℤ := endpoint - prefixSum xs i.val

theorem row_add_shift (endpoint : ℤ) (xs : List ℤ) (i : Fin xs.length) :
    row endpoint xs i + xs[i.val] = column endpoint xs i := by
  unfold row column
  rw [prefixSum_succ]
  abel

/-- The rows and columns agree after accounting for the route's two endpoints. -/
theorem path_endpoints (endpoint : ℤ) (xs : List ℤ) :
    ((endpoint - xs.sum) :: List.ofFn (column endpoint xs)).Perm (endpoint :: List.ofFn (row endpoint xs)) := by
  let steps (i : Fin (xs.length + 1)) := endpoint - prefixSum xs i.val
  have h₀ : List.ofFn steps = endpoint :: List.ofFn (row endpoint xs) := by
    rw [List.ofFn_succ]
    change (endpoint - prefixSum xs 0) :: List.ofFn (row endpoint xs) = _
    simp [prefixSum]
  have h₁ : List.ofFn steps = List.ofFn (column endpoint xs) ++ [endpoint - xs.sum] := by
    rw [List.ofFn_succ_last]
    change List.ofFn (column endpoint xs) ++ [endpoint - prefixSum xs xs.length] = _
    simp [prefixSum]
  rw [← h₀, h₁]
  simpa only [List.append_nil] using (List.perm_middle (a := endpoint - xs.sum)
    (l₁ := List.ofFn (column endpoint xs)) (l₂ := [])).symm

/-- Every minimal zero-sum list gives a cycle with distinct rows and columns. -/
theorem cycle (endpoint : ℤ) (xs : List ℤ) (hMin : IsMinimalZeroSum (xs : Multiset ℤ)) :
    (List.ofFn (row endpoint xs)).Nodup ∧ (List.ofFn (column endpoint xs)).Nodup ∧
      (List.ofFn (row endpoint xs)).Perm (List.ofFn (column endpoint xs)) := by
  have hSum : xs.sum = 0 := hMin.2.1
  have hp := path_endpoints endpoint xs
  rw [hSum, sub_zero] at hp
  have hPerm := hp.cons_inv.symm
  have hCol : (List.ofFn (column endpoint xs)).Nodup := by
    apply List.nodup_ofFn_ofInjective
    intro i j h
    apply Fin.ext
    apply prefix_injective_of_minimal_zero_sum xs hMin i.isLt j.isLt
    unfold column at h
    exact sub_right_inj.mp h
  exact ⟨hPerm.nodup_iff.mpr hCol, hCol, hPerm⟩

end HarmoniousTrees.IntegerRoutes
