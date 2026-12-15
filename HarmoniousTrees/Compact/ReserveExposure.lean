module

public import HarmoniousTrees.Compact.ShiftSampling
public import HarmoniousTrees.Compact.AdaptiveTail

@[expose] public section

/-! Adaptive placement of all trades while retaining the translation-law bounds. -/

namespace HarmoniousTrees.Compact

open Finset DenseExact TradePlacement

variable {G J : Type*} [AddCommGroup G] [Fintype G] [DecidableEq G] [Fintype J]

def reserveSites (initial : J → Finset G) (shape : ℕ → J → Finset G) :
    ∀ n, (Fin n → G) → J → Finset G
  | 0, _, j => initial j
  | n + 1, history, j => reserveSites initial shape n (Fin.init history) j ∪
      translated (shape n j) (history (Fin.last n))

def legalReserveHistory (initial : J → Finset G) (shape : ℕ → J → Finset G) :
    ∀ n, (Fin n → G) → Prop
  | 0, _ => True
  | n + 1, history => legalReserveHistory initial shape n (Fin.init history) ∧
      ∀ j, Disjoint (translated (shape n j) (history (Fin.last n)))
        (reserveSites initial shape n (Fin.init history) j)

omit [Fintype G] [Fintype J] in
theorem reserveSites_card_le (initial : J → Finset G) (shape : ℕ → J → Finset G)
    (n : ℕ) (history : Fin n → G) (j : J) :
    (reserveSites initial shape n history j).card ≤ (initial j).card + ∑ i ∈ range n, (shape i j).card := by
  induction n with
  | zero => simp [reserveSites]
  | succ n ih =>
    change (reserveSites initial shape n (Fin.init history) j ∪ translated (shape n j) (history (Fin.last n))).card ≤ _
    refine (card_union_le _ _).trans ?_
    rw [card_translated, sum_range_succ, ← Nat.add_assoc]
    exact Nat.add_le_add_right (ih (Fin.init history)) _

/-- Every next shift is supported on legal choices. All of its nonnegative
expected costs are bounded by twice those under uniform translation. -/
theorem exists_reserve_history_law (initial : J → Finset G) (shape : ℕ → J → Finset G) (k : ℕ)
    (hBudget : ∀ n < k, 2 * (∑ j, (shape n j).card * ((initial j).card + ∑ i ∈ range n, (shape i j).card)) ≤
      Fintype.card G) :
    ∃ next : ∀ n, (Fin n → G) → FiniteLaw G,
      (∀ n history f, (∀ z, 0 ≤ f z) → (next n history).expect f ≤ 2 * (FiniteLaw.uniform G).expect f) ∧
      ∀ n ≤ k, ∀ history, supportedHistory next n history → legalReserveHistory initial shape n history := by
  classical
  have hStep (n : ℕ) (hn : n < k) (history : Fin n → G) :
      2 * (∑ j, (shape n j).card * (reserveSites initial shape n history j).card) ≤ Fintype.card G :=
    (Nat.mul_le_mul_left 2 (sum_le_sum (fun j _ =>
      Nat.mul_le_mul_left _ (reserveSites_card_le initial shape n history j)))).trans (hBudget n hn)
  have hChoice (n : ℕ) (hn : n < k) (history : Fin n → G) :=
    exists_legal_shift_law (shape n) (reserveSites initial shape n history) (hStep n hn history)
  choose law hSupport hDom using hChoice
  let base := FiniteLaw.uniform G
  let next (n : ℕ) (history : Fin n → G) := if hn : n < k then law n hn history else base
  refine ⟨next, ?_, ?_⟩
  · intro n history f hf
    unfold next
    split_ifs with hn
    · exact hDom n hn history f hf
    · have hNonneg := base.expect_le (f := fun _ => 0) hf
      rw [FiniteLaw.expect_const] at hNonneg
      change base.expect f ≤ 2 * base.expect f
      linarith
  · intro n
    induction n with
    | zero => exact fun _ _ _ => trivial
    | succ n ih =>
      intro hn history hHistory
      obtain ⟨hPast, hLast⟩ := hHistory
      have hn' : n < k := by omega
      have hp : 0 < (law n hn' (Fin.init history)).weight (history (Fin.last n)) := by
        simpa only [next, dite_eq_left hn'] using hLast
      exact ⟨ih hn'.le (Fin.init history) hPast, hSupport n hn' (Fin.init history) _ hp⟩

omit [Fintype G] [Fintype J] in
theorem legalReserveHistory.card_sites (initial : J → Finset G) (shape : ℕ → J → Finset G)
    (n : ℕ) (history : Fin n → G) (hLegal : legalReserveHistory initial shape n history) (j : J) :
    (reserveSites initial shape n history j).card = (initial j).card + ∑ i ∈ range n, (shape i j).card := by
  induction n with
  | zero => simp [reserveSites]
  | succ n ih =>
    obtain ⟨hPast, hNew⟩ := hLegal
    change (reserveSites initial shape n (Fin.init history) j ∪ translated (shape n j) (history (Fin.last n))).card = _
    rw [card_union_of_disjoint (hNew j).symm, card_translated, ih _ hPast, sum_range_succ, Nat.add_assoc]

omit [Fintype G] [Fintype J] in
theorem translated_subset_reserveSites (initial : J → Finset G) (shape : ℕ → J → Finset G)
    {n : ℕ} (history : Fin n → G) (j : J) (i : Fin n) :
    translated (shape i.val j) (history i) ⊆ reserveSites initial shape n history j := by
  induction n with
  | zero => exact i.elim0
  | succ n ih =>
    by_cases hi : i.val = n
    · have he : i = Fin.last n := Fin.ext hi
      subst i
      exact subset_union_right
    · let i₀ : Fin n := ⟨i.val, by omega⟩
      have hGet : Fin.init history i₀ = history i := rfl
      have hSub := ih (Fin.init history) i₀
      rw [hGet] at hSub
      exact hSub.trans subset_union_left

omit [Fintype G] [Fintype J] in
theorem initial_subset_reserveSites (initial : J → Finset G) (shape : ℕ → J → Finset G)
    {n : ℕ} (history : Fin n → G) (j : J) :
    initial j ⊆ reserveSites initial shape n history j := by
  induction n with
  | zero => exact subset_rfl
  | succ n ih => exact (ih (Fin.init history)).trans subset_union_left

omit [Fintype G] [Fintype J] in
theorem legalReserveHistory.disjoint_initial {initial : J → Finset G} {shape : ℕ → J → Finset G}
    {n : ℕ} {history : Fin n → G} (hLegal : legalReserveHistory initial shape n history)
    (j : J) (i : Fin n) : Disjoint (translated (shape i.val j) (history i)) (initial j) := by
  induction n with
  | zero => exact i.elim0
  | succ n ih =>
    obtain ⟨hPast, hNew⟩ := hLegal
    by_cases hi : i.val = n
    · have he : i = Fin.last n := Fin.ext hi
      subst i
      exact (hNew j).mono_right (initial_subset_reserveSites _ _ _ _)
    · let i₀ : Fin n := ⟨i.val, by omega⟩
      exact ih hPast i₀

omit [Fintype G] [Fintype J] in
theorem legalReserveHistory.disjoint_translates {initial : J → Finset G} {shape : ℕ → J → Finset G}
    {n : ℕ} {history : Fin n → G} (hLegal : legalReserveHistory initial shape n history)
    (j : J) (i q : Fin n) (h : i < q) :
    Disjoint (translated (shape i.val j) (history i)) (translated (shape q.val j) (history q)) := by
  induction n with
  | zero => exact i.elim0
  | succ n ih =>
    obtain ⟨hPast, hNew⟩ := hLegal
    have hi : i.val < n := by have := i.isLt; have := q.isLt; change i.val < q.val at h; omega
    let i₀ : Fin n := ⟨i.val, hi⟩
    by_cases hq : q.val = n
    · have he : q = Fin.last n := Fin.ext hq
      subst q
      exact (hNew j).symm.mono_left (translated_subset_reserveSites _ _ (Fin.init history) j i₀)
    · let q₀ : Fin n := ⟨q.val, by have := q.isLt; omega⟩
      exact ih hPast i₀ q₀ h

theorem uniform_reserve_budget (initial : J → Finset G) (shape : ℕ → J → Finset G)
    {k b s m : ℕ}
    (hInitial : ∀ j, (initial j).card ≤ b)
    (hIndividual : ∀ i < k, ∀ j, (shape i j).card ≤ s)
    (hTotal : ∀ j, ∑ i ∈ range k, (shape i j).card ≤ m)
    (hSpace : 2 * (Fintype.card J * (s * (b + m))) ≤ Fintype.card G) :
    ∀ n < k, 2 * (∑ j, (shape n j).card *
      ((initial j).card + ∑ i ∈ range n, (shape i j).card)) ≤ Fintype.card G := by
  intro n hn
  refine (Nat.mul_le_mul_left 2 ?_).trans hSpace
  calc
    _ ≤ ∑ _j : J, s * (b + m) := by
      apply sum_le_sum
      intro j _
      have hp : ∑ i ∈ range n, (shape i j).card ≤ m :=
        (sum_le_sum_of_subset_of_nonneg (range_mono hn.le) (fun _ _ _ => Nat.zero_le _)).trans (hTotal j)
      exact Nat.mul_le_mul (hIndividual n hn j) (Nat.add_le_add (hInitial j) hp)
    _ = _ := by simp only [sum_const, card_univ, nsmul_eq_mul, Nat.cast_id]

theorem exists_legal_reserve_history (initial : J → Finset G) (shape : ℕ → J → Finset G) (k : ℕ)
    (hBudget : ∀ n < k, 2 * (∑ j, (shape n j).card * ((initial j).card + ∑ i ∈ range n, (shape i j).card)) ≤
      Fintype.card G) :
    ∃ history : Fin k → G, legalReserveHistory initial shape k history := by
  classical
  obtain ⟨next, _, hLegal⟩ := exists_reserve_history_law initial shape k hBudget
  let joint := historyLaw next k
  have hExists : ∃ history, 0 < joint.weight history := by
    by_contra! hn
    have hZero (x : Fin k → G) : joint.weight x = 0 := le_antisymm (hn x) (joint.nonnegative x)
    have h := joint.total
    simp only [hZero, sum_const_zero, zero_ne_one] at h
  obtain ⟨history, hPos⟩ := hExists
  exact ⟨history, hLegal k le_rfl history (supportedHistory_of_weight_pos next k history hPos)⟩

end HarmoniousTrees.Compact
