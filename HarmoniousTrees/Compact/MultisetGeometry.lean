module

public import HarmoniousTrees.WeightedGreedyHypergraph

@[expose] public section

/-! A labelled multiset is represented by its distinct occurrence indices. -/

open Finset
open scoped BigOperators

namespace HarmoniousTrees.CompactDense

open WeightedGreedy

variable {G : Type*} [Fintype G] [DecidableEq G] [AddCommGroup G] {s : ℕ}

noncomputable section

abbrev Occurrence (s : ℕ) (G : Type*) := Fin s ⊕ G

def multiplicity (w : Fin s → G) (x : G) : ℕ := (univ.filter (fun i => w i = x)).card

omit [AddCommGroup G] in
theorem sum_multiplicity_weighted (w : Fin s → G) (f : G → ℝ) :
    (∑ x, (multiplicity w x : ℝ)*f x) = ∑ i, f (w i) := by
  calc
    _ = ∑ x : G, ∑ i : Fin s, if w i = x then f x else 0 := by
      apply sum_congr rfl
      intro x _
      rw [← sum_filter, sum_const, nsmul_eq_mul]
      rfl
    _ = ∑ i : Fin s, ∑ x : G, if w i = x then f x else 0 := sum_comm
    _ = _ := by simp

omit [AddCommGroup G] in
theorem sum_multiplicity (w : Fin s → G) : (∑ x, (multiplicity w x : ℝ)) = s := by
  simpa using sum_multiplicity_weighted w (fun _ => 1)

def indicator (S : Finset G) (x : G) : ℝ := if x ∈ S then 1 else 0

omit [AddCommGroup G] in
theorem sum_indicator (S : Finset G) : (∑ x, indicator S x) = S.card := by
  unfold indicator
  rw [← sum_filter]
  simp

omit [AddCommGroup G] in
theorem sum_indicator_sq (S : Finset G) : (∑ x, (indicator S x)^2) = S.card := by
  have h (x : G) : (indicator S x)^2 = indicator S x := by unfold indicator; split_ifs <;> norm_num
  simp_rw [h]
  exact sum_indicator S

def goodPairs (w : Fin s → G) (V C : Finset G) : Finset (Fin s × G) :=
  ((univ : Finset (Fin s)).product V).filter (fun p => w p.1 + p.2 ∈ C)

omit [Fintype G] in
@[simp] theorem mem_goodPairs {w : Fin s → G} {V C : Finset G} {p : Fin s × G} :
    p ∈ goodPairs w V C ↔ p.2 ∈ V ∧ w p.1 + p.2 ∈ C := by
  rcases p with ⟨i,y⟩
  simp [goodPairs]

def candidate (w : Fin s → G) (p : Fin s × G) : Edge (Occurrence s G) :=
  ![Sum.inl p.1, Sum.inr p.2, Sum.inr (w p.1 + p.2)]

omit [Fintype G] [DecidableEq G] in
theorem candidate_injective (w : Fin s → G) : Function.Injective (candidate w) := by
  intro a b h
  have h₀ : (Sum.inl a.1 : Occurrence s G) = Sum.inl b.1 := congrFun h 0
  have h₁ : (Sum.inr a.2 : Occurrence s G) = Sum.inr b.2 := congrFun h 1
  exact Prod.ext (Sum.inl.inj h₀) (Sum.inr.inj h₁)

def matchingParts (V C : Finset G) : Fin 3 → Finset (Occurrence s G) :=
  ![(univ : Finset (Fin s)).image Sum.inl, V.image Sum.inr, C.image Sum.inr]

def weightedState (w : Fin s → G) (V C : Finset G) : State (Occurrence s G) where
  parts := matchingParts V C
  weight e := if e ∈ (goodPairs w V C).image (candidate w) then 1 else 0
  weight_nonneg e := by split_ifs <;> norm_num
  support e he i := by
    split_ifs at he with h
    · obtain ⟨p, hp, rfl⟩ := mem_image.1 h
      obtain ⟨hpV, hpC⟩ := mem_goodPairs.1 hp
      fin_cases i
      · exact mem_image_of_mem _ (mem_univ _)
      · exact mem_image_of_mem _ hpV
      · exact mem_image_of_mem _ hpC
    · exact (lt_irrefl 0 he).elim

omit [Fintype G] in
theorem weightedState_parts_card (w : Fin s → G) {V C : Finset G} (hV : V.card = s) (hC : C.card = s)
    (i : Fin 3) : ((weightedState w V C).parts i).card = s := by
  fin_cases i
  · change ((univ : Finset (Fin s)).image (Sum.inl : Fin s → Occurrence s G)).card = s
    rw [card_image_of_injective _ Sum.inl_injective, card_univ, Fintype.card_fin]
  · change (V.image (Sum.inr : G → Occurrence s G)).card = s
    rw [card_image_of_injective _ Sum.inr_injective, hV]
  · change (C.image (Sum.inr : G → Occurrence s G)).card = s
    rw [card_image_of_injective _ Sum.inr_injective, hC]

omit [Fintype G] in
theorem positive_weight_iff {w : Fin s → G} {V C : Finset G} {e : Edge (Occurrence s G)} :
    0 < (weightedState w V C).weight e ↔ ∃ p ∈ goodPairs w V C, candidate w p = e := by
  change 0 < (if e ∈ (goodPairs w V C).image (candidate w) then (1 : ℝ) else 0) ↔ _
  split_ifs with he
  · exact ⟨fun _ => mem_image.1 he, fun _ => zero_lt_one⟩
  · exact ⟨fun h => (lt_irrefl _ h).elim, fun h => (he (mem_image.2 h)).elim⟩

private theorem sum_supported_weights (w : Fin s → G) (V C : Finset G) (P : Edge (Occurrence s G) → Prop)
    [DecidablePred P] :
    (∑ e, if P e then (weightedState w V C).weight e else 0) =
      ((goodPairs w V C).filter (fun p => P (candidate w p))).card := by
  let F := (goodPairs w V C).image (candidate w)
  calc
    _ = ∑ e ∈ F, if P e then (1 : ℝ) else 0 := by
      have hF : (univ : Finset (Edge (Occurrence s G))).filter (· ∈ F) = F := by ext; simp
      rw [← hF, sum_filter]
      apply sum_congr rfl
      intro e _
      change (if P e then (if e ∈ F then (1 : ℝ) else 0) else 0) = _
      by_cases he : e ∈ F <;> by_cases hp : P e <;> simp [he,hp]
    _ = _ := by rw [sum_image (candidate_injective w).injOn, ← sum_filter, sum_const, nsmul_eq_mul, mul_one]

theorem weightedState_degree_card (w : Fin s → G) (V C : Finset G) (x : Vertex (Occurrence s G)) :
    (weightedState w V C).degree x =
      ((goodPairs w V C).filter (fun p => candidate w p x.1 = x.2)).card :=
  sum_supported_weights w V C _

theorem weightedState_codegree_card (w : Fin s → G) (V C : Finset G) (x y : Vertex (Occurrence s G)) :
    (weightedState w V C).codegree x y =
      ((goodPairs w V C).filter (fun p => candidate w p x.1 = x.2 ∧ candidate w p y.1 = y.2)).card :=
  sum_supported_weights w V C _

theorem weightedState_degree_first (w : Fin s → G) (V C : Finset G) (i : Fin s) :
    (weightedState w V C).degree (0, Sum.inl i) = ∑ y ∈ V, indicator C (w i+y) := by
  rw [weightedState_degree_card]
  have hF : (goodPairs w V C).filter (fun p => candidate w p 0 = Sum.inl i) =
      (V.filter (fun y => w i+y ∈ C)).image (fun y => (i,y)) := by
    ext ⟨j,y⟩
    constructor
    · intro h
      obtain ⟨hp, hij⟩ := mem_filter.1 h
      have hji : j = i := Sum.inl.inj hij
      subst j
      exact mem_image.2 ⟨y, mem_filter.2 (mem_goodPairs.1 hp), rfl⟩
    · rintro h
      obtain ⟨z,hz,he⟩ := mem_image.1 h
      have hji : i = j := congrArg Prod.fst he
      have hzy : z = y := congrArg Prod.snd he
      subst j
      subst z
      exact mem_filter.2 ⟨mem_goodPairs.2 (mem_filter.1 hz), rfl⟩
  change (((goodPairs w V C).filter (fun p => candidate w p 0 = Sum.inl i)).card : ℝ) = _
  rw [hF, card_image_of_injective _ (fun _ _ h => congrArg Prod.snd h)]
  simp only [indicator, ← sum_filter, sum_const, nsmul_eq_mul, mul_one]

theorem weightedState_degree_second (w : Fin s → G) {V C : Finset G} {y : G} (hy : y ∈ V) :
    (weightedState w V C).degree (1, Sum.inr y) = ∑ i, indicator C (w i+y) := by
  rw [weightedState_degree_card]
  have hF : (goodPairs w V C).filter (fun p => candidate w p 1 = Sum.inr y) =
      (univ.filter (fun i => w i+y ∈ C)).image (fun i => (i,y)) := by
    ext ⟨i,z⟩
    constructor
    · intro h
      obtain ⟨hp, hzy⟩ := mem_filter.1 h
      have hzy' : z = y := Sum.inr.inj hzy
      subst z
      exact mem_image.2 ⟨i, mem_filter.2 ⟨mem_univ _, (mem_goodPairs.1 hp).2⟩, rfl⟩
    · rintro h
      obtain ⟨j,hj,he⟩ := mem_image.1 h
      have hij : j = i := congrArg Prod.fst he
      have hzy : y = z := congrArg Prod.snd he
      subst j
      subst z
      exact mem_filter.2 ⟨mem_goodPairs.2 ⟨hy, (mem_filter.1 hj).2⟩, rfl⟩
  change (((goodPairs w V C).filter (fun p => candidate w p 1 = Sum.inr y)).card : ℝ) = _
  rw [hF, card_image_of_injective _ (fun _ _ h => congrArg Prod.fst h)]
  simp only [indicator, ← sum_filter, sum_const, nsmul_eq_mul, mul_one]

theorem weightedState_degree_third (w : Fin s → G) {V C : Finset G} {z : G} (hz : z ∈ C) :
    (weightedState w V C).degree (2, Sum.inr z) = ∑ i, indicator V (z-w i) := by
  rw [weightedState_degree_card]
  have hF : (goodPairs w V C).filter (fun p => candidate w p 2 = Sum.inr z) =
      (univ.filter (fun i => z-w i ∈ V)).image (fun i => (i,z-w i)) := by
    ext ⟨i,y⟩
    constructor
    · intro h
      obtain ⟨hp, hc⟩ := mem_filter.1 h
      have hEq : w i+y = z := Sum.inr.inj hc
      have hy : z-w i = y := by rw [← hEq]; abel
      exact mem_image.2 ⟨i, mem_filter.2 ⟨mem_univ _, hy ▸ (mem_goodPairs.1 hp).1⟩, Prod.ext rfl hy⟩
    · rintro h
      obtain ⟨j,hj,he⟩ := mem_image.1 h
      have hij : j = i := congrArg Prod.fst he
      subst j
      have hy : z-w i = y := congrArg Prod.snd he
      have hEq : w i+y = z := by rw [← hy]; abel
      refine mem_filter.2 ⟨mem_goodPairs.2 ⟨hy ▸ (mem_filter.1 hj).2, hEq ▸ hz⟩, ?_⟩
      change Sum.inr (w i+y) = Sum.inr z
      rw [hEq]
  change (((goodPairs w V C).filter (fun p => candidate w p 2 = Sum.inr z)).card : ℝ) = _
  rw [hF, card_image_of_injective _ (fun _ _ h => congrArg Prod.fst h)]
  simp only [indicator, ← sum_filter, sum_const, nsmul_eq_mul, mul_one]

private theorem weightedState_codegree_first (w : Fin s → G) (V C : Finset G)
    (x y : Occurrence s G) (j : Fin 3) (hj : j ≠ 0) :
    (weightedState w V C).codegree (0,x) (j,y) ≤ 1 := by
  rw [weightedState_codegree_card]
  apply Nat.cast_le_one.2
  apply card_le_one.2
  intro p hp q hq
  obtain ⟨_, hp0, hpj⟩ := mem_filter.1 hp
  obtain ⟨_, hq0, hqj⟩ := mem_filter.1 hq
  have heq : p.1 = q.1 := Sum.inl.inj (hp0.trans hq0.symm)
  have hEqj := hpj.trans hqj.symm
  refine Prod.ext heq ?_
  fin_cases j
  · exact (hj rfl).elim
  · exact Sum.inr.inj hEqj
  · have hSum : w p.1+p.2 = w q.1+q.2 := Sum.inr.inj hEqj
    rw [heq] at hSum
    exact add_left_cancel hSum

private theorem weightedState_codegree_second_third (w : Fin s → G) (V C : Finset G)
    (x y : Occurrence s G) {r : ℕ} (hMultiplicity : ∀ z, multiplicity w z ≤ r) :
    (weightedState w V C).codegree (1,x) (2,y) ≤ r := by
  rw [weightedState_codegree_card]
  apply Nat.cast_le.2
  let F := (goodPairs w V C).filter (fun p => candidate w p 1 = x ∧ candidate w p 2 = y)
  change F.card ≤ r
  by_cases hF : F.Nonempty
  · obtain ⟨p₀,hp₀⟩ := hF
    obtain ⟨_,hp₀₁,hp₀₂⟩ := mem_filter.1 hp₀
    have hCol (p : Fin s × G) (hp : p ∈ F) : p.2 = p₀.2 :=
      Sum.inr.inj ((mem_filter.1 hp).2.1.trans hp₀₁.symm)
    have hMap : Set.MapsTo Prod.fst (F : Set (Fin s × G))
        (↑(univ.filter (fun i => w i = w p₀.1)) : Set (Fin s)) := by
      intro p hp
      apply mem_filter.2
      refine ⟨mem_univ _, ?_⟩
      have h := Sum.inr.inj ((mem_filter.1 hp).2.2.trans hp₀₂.symm)
      have hEq : w p.1+p.2 = w p₀.1+p₀.2 := h
      rw [hCol p hp] at hEq
      exact add_right_cancel hEq
    have hInj : Set.InjOn Prod.fst (F : Set (Fin s × G)) :=
      fun p hp q hq he => Prod.ext he ((hCol p hp).trans (hCol q hq).symm)
    exact (card_le_card_of_injOn Prod.fst hMap hInj).trans (hMultiplicity _)
  · have hEmpty : F = ∅ := not_nonempty_iff_eq_empty.1 hF
    simp [hEmpty]

theorem weightedState_codegree_bound (w : Fin s → G) (V C : Finset G) {r : ℕ}
    (hr : 1 ≤ r) (hMultiplicity : ∀ z, multiplicity w z ≤ r)
    (x y : Vertex (Occurrence s G)) (hxy : x.1 ≠ y.1) : (weightedState w V C).codegree x y ≤ r := by
  have hSymm (a b : Vertex (Occurrence s G)) : (weightedState w V C).codegree a b =
      (weightedState w V C).codegree b a := by simp [State.codegree, and_comm]
  rcases x with ⟨i,x⟩
  rcases y with ⟨j,y⟩
  change i ≠ j at hxy
  have hr' : (1 : ℝ) ≤ r := by exact_mod_cast hr
  fin_cases i <;> fin_cases j
  · exact (hxy rfl).elim
  · exact (weightedState_codegree_first w V C x y 1 (by decide)).trans hr'
  · exact (weightedState_codegree_first w V C x y 2 (by decide)).trans hr'
  · rw [hSymm]
    exact (weightedState_codegree_first w V C y x 1 (by decide)).trans hr'
  · exact (hxy rfl).elim
  · exact weightedState_codegree_second_third w V C x y hMultiplicity
  · rw [hSymm]
    exact (weightedState_codegree_first w V C y x 2 (by decide)).trans hr'
  · rw [hSymm]
    exact weightedState_codegree_second_third w V C y x hMultiplicity
  · exact (hxy rfl).elim

end

end HarmoniousTrees.CompactDense
