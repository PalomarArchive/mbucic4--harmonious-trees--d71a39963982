module

public import HarmoniousTrees.BoundedSkeletonResidues
public import HarmoniousTrees.IntegerRayRouting
public import HarmoniousTrees.Main

@[expose] public section

/-!
Extract the missing rows and columns of the bounded-routing skeleton tree,
and apply the disjoint integer ray construction.
-/

namespace HarmoniousTrees.BoundedSkeletonResidues

open Finset

def vertexEquiv (n : ℕ) : Vertex n ≃ Fin 3 ⊕ Fin n where
  toFun
    | .hub => .inl 0
    | .u => .inl 1
    | .v => .inl 2
    | .ordinary i => .inr i
  invFun
    | .inl i => if i = 0 then .hub else if i = 1 then .u else .v
    | .inr i => .ordinary i
  left_inv := by intro w; cases w <;> rfl
  right_inv := by
    rintro (i | i)
    · fin_cases i <;> rfl
    · rfl

instance (n : ℕ) : Fintype (Vertex n) := Fintype.ofEquiv _ (vertexEquiv n).symm

variable {n : ℕ}

def rows (n : ℕ) : Finset ℤ := univ.image (Vertex.label n)

def edgeColour (G : SimpleGraph (Vertex n)) (e : G.edgeSet) : ℤ :=
  HarmoniousTrees.edgeSum (Vertex.label n) e.val

noncomputable def columns (G : SimpleGraph (Vertex n)) : Finset ℤ := by
  classical
  let : Fintype G.edgeSet := G.fintypeEdgeSet
  exact univ.image (edgeColour G)

theorem mem_rows (z : ℤ) : z ∈ rows n ↔ ∃ w : Vertex n, Vertex.label n w = z := by
  simp [rows]

theorem mem_columns (G : SimpleGraph (Vertex n)) (z : ℤ) :
    z ∈ columns G ↔ ∃ x y, G.Adj x y ∧ Vertex.label n x + Vertex.label n y = z := by
  classical
  unfold columns
  constructor
  · intro h
    obtain ⟨⟨e, hEdge⟩, hMem, he⟩ := Finset.mem_image.mp h
    clear hMem
    change HarmoniousTrees.edgeSum (Vertex.label n) e = z at he
    revert hEdge he
    refine e.inductionOn ?_
    intro x y hEdge he
    exact ⟨x, y, hEdge, he⟩
  · rintro ⟨x, y, hAdj, he⟩
    exact Finset.mem_image.mpr ⟨⟨s(x, y), hAdj⟩, Finset.mem_univ _, he⟩

private theorem hub_edge_unique {G : SimpleGraph (Vertex n)} {w x y : Vertex n} (hxy : G.Adj x y)
    (he : Vertex.label n w = Vertex.label n x + Vertex.label n y) :
    s(Vertex.hub, w) = s(x, y) := by
  by_cases hx : x = .hub
  · subst x
    have hw : w = y := labels_injective n (by simpa [Vertex.label] using he)
    subst w
    rfl
  · by_cases hy : y = .hub
    · subst y
      have hw : w = x := labels_injective n (by simpa [Vertex.label] using he)
      subst w
      exact Sym2.eq_swap
    · exact (off_hub_column_ne_row hx hy hxy.ne he.symm).elim

private theorem endpoint_colours_injective {G : SimpleGraph (Vertex n)} {x y a b : Vertex n}
    (hxy : G.Adj x y) (hab : G.Adj a b)
    (he : Vertex.label n x + Vertex.label n y = Vertex.label n a + Vertex.label n b) :
    s(x, y) = s(a, b) := by
  by_cases hx : x = .hub
  · subst x
    apply hub_edge_unique hab
    simpa only [Vertex.label, zero_add] using he
  · by_cases hy : y = .hub
    · subst y
      calc
        s(x, Vertex.hub) = s(Vertex.hub, x) := Sym2.eq_swap
        _ = s(a, b) := hub_edge_unique hab (by simpa only [Vertex.label, add_zero] using he)
    · by_cases ha : a = .hub
      · subst a
        exact (off_hub_column_ne_row hx hy hxy.ne (by simpa only [Vertex.label, zero_add] using he)).elim
      · by_cases hb : b = .hub
        · subst b
          exact (off_hub_column_ne_row hx hy hxy.ne (by simpa only [Vertex.label, add_zero] using he)).elim
        · have hp := off_hub_modB_distinguishes_edges hx hy hxy.ne ha hb hab.ne
            (congrArg (· % modB n) he)
          rcases hp with ⟨rfl, rfl⟩ | ⟨rfl, rfl⟩
          · rfl
          · exact Sym2.eq_swap

theorem edgeColour_injective (G : SimpleGraph (Vertex n)) : Function.Injective (edgeColour G) := by
  rintro ⟨a, ha⟩ ⟨b, hb⟩ he
  apply Subtype.ext
  change HarmoniousTrees.edgeSum (Vertex.label n) a = HarmoniousTrees.edgeSum (Vertex.label n) b at he
  revert ha hb he
  refine a.inductionOn ?_
  intro x y hxy hb he
  revert hb he
  refine b.inductionOn ?_
  intro x' y' huv he
  exact endpoint_colours_injective hxy huv he

theorem row_mem_columns_iff (G : SimpleGraph (Vertex n)) (w : Vertex n) :
    Vertex.label n w ∈ columns G ↔ G.Adj .hub w := by
  rw [mem_columns]
  constructor
  · rintro ⟨x, y, hAdj, he⟩
    have he' := hub_edge_unique hAdj he.symm
    change s(Vertex.hub, w) ∈ G.edgeSet
    rw [he']
    exact hAdj
  · intro hAdj
    exact ⟨.hub, w, hAdj, zero_add _⟩

noncomputable def gap (G : SimpleGraph (Vertex n)) : ℤ := by
  classical
  exact if G.Adj .hub .u then 0 else -modA n

noncomputable def starts (G : SimpleGraph (Vertex n)) : Finset ℤ :=
  columns G \ rows n

noncomputable def targets (G : SimpleGraph (Vertex n)) : Finset ℤ :=
  (rows n \ columns G).erase (gap G)

noncomputable def occupied (G : SimpleGraph (Vertex n)) : Finset ℤ :=
  rows n ∪ columns G

theorem gap_mem (G : SimpleGraph (Vertex n)) : gap G ∈ rows n \ columns G := by
  classical
  by_cases hAdj : G.Adj .hub .u
  · rw [gap, ite_eq_left hAdj]
    exact Finset.mem_sdiff.mpr ⟨(mem_rows _).mpr ⟨.hub, rfl⟩,
      fun he => ((row_mem_columns_iff G .hub).mp he).ne rfl⟩
  · rw [gap, ite_eq_right hAdj]
    exact Finset.mem_sdiff.mpr ⟨(mem_rows _).mpr ⟨.u, rfl⟩,
      fun he => hAdj ((row_mem_columns_iff G .u).mp he)⟩

theorem u_label_not_target (G : SimpleGraph (Vertex n)) : Vertex.label n .u ∉ targets G := by
  classical
  intro h
  obtain ⟨hNe, hMem⟩ := Finset.mem_erase.mp h
  by_cases hAdj : G.Adj .hub .u
  · exact (Finset.mem_sdiff.mp hMem).2 ((row_mem_columns_iff G .u).mpr hAdj)
  · exact hNe (by simp [gap, hAdj, Vertex.label])

theorem rows_card (n : ℕ) : (rows n).card = Nat.card (Vertex n) := by
  rw [rows, Finset.card_image_of_injective _ (labels_injective n), Finset.card_univ,
    Nat.card_eq_fintype_card]

theorem columns_card (G : SimpleGraph (Vertex n)) : (columns G).card = Nat.card G.edgeSet := by
  classical
  let : Fintype G.edgeSet := G.fintypeEdgeSet
  change (Finset.univ.image (edgeColour G)).card = Nat.card G.edgeSet
  rw [Finset.card_image_of_injective _ (edgeColour_injective G), Finset.card_univ,
    Nat.card_eq_fintype_card]

theorem starts_targets_card {G : SimpleGraph (Vertex n)} (hTree : G.IsTree) :
    (starts G).card = (targets G).card := by
  classical
  have hRows := rows_card n
  have hCols := columns_card G
  have hTreeCount := hTree.ncard_edgeSet_add_one
  change Nat.card G.edgeSet + 1 = Nat.card (Vertex n) at hTreeCount
  have h₁ := Finset.card_sdiff_add_card_inter (columns G) (rows n)
  have h₂ := Finset.card_sdiff_add_card_inter (rows n) (columns G)
  rw [Finset.inter_comm] at h₁
  have hTarget := Finset.card_erase_add_one (gap_mem G)
  change (columns G \ rows n).card = ((rows n \ columns G).erase (gap G)).card
  omega

theorem start_column {G : SimpleGraph (Vertex n)} {s : ℤ} (hs : s ∈ starts G) :
    ∃ x y, G.Adj x y ∧ x ≠ .hub ∧ y ≠ .hub ∧ Vertex.label n x + Vertex.label n y = s := by
  obtain ⟨hColumn, hNotRow⟩ := Finset.mem_sdiff.mp hs
  obtain ⟨x, y, hAdj, he⟩ := (mem_columns G s).mp hColumn
  refine ⟨x, y, hAdj, ?_, ?_, he⟩
  · intro hx
    subst x
    exact hNotRow ((mem_rows s).mpr ⟨y, by simpa only [Vertex.label, zero_add] using he⟩)
  · intro hy
    subst y
    exact hNotRow ((mem_rows s).mpr ⟨x, by simpa only [Vertex.label, add_zero] using he⟩)

theorem target_row {G : SimpleGraph (Vertex n)} {t : ℤ} (ht : t ∈ targets G) :
    ∃ x, x ≠ .u ∧ Vertex.label n x = t := by
  have hRow := (Finset.mem_sdiff.mp (Finset.mem_of_mem_erase ht)).1
  obtain ⟨x, hx⟩ := (mem_rows t).mp hRow
  refine ⟨x, ?_, hx⟩
  intro he
  subst x
  exact u_label_not_target G (hx.symm ▸ ht)

theorem starts_bounds (G : SimpleGraph (Vertex n)) :
    ∀ s ∈ starts G, 0 ≤ s ∧ s ≤ 8 * modA n := by
  intro s hs
  obtain ⟨x, y, hAdj, hx, hy, rfl⟩ := start_column hs
  exact off_hub_column_bounds hx hy hAdj.ne

theorem targets_bounds (G : SimpleGraph (Vertex n)) :
    ∀ t ∈ targets G, 0 ≤ t ∧ t ≤ 8 * modA n := by
  intro t ht
  obtain ⟨x, hx, rfl⟩ := target_row ht
  exact endpoint_row_bounds hx

theorem starts_modB_inj (G : SimpleGraph (Vertex n)) : Set.InjOn (· % modB n) (↑(starts G) : Set ℤ) := by
  intro s hs t ht h
  obtain ⟨x, y, hAdj, hx, hy, rfl⟩ := start_column hs
  obtain ⟨a, b, hAdj', ha, hb, rfl⟩ := start_column ht
  exact (off_hub_modB_distinguishes_edges hx hy hAdj.ne ha hb hAdj'.ne h).sum_eq (Vertex.label n)

theorem targets_modA_inj (G : SimpleGraph (Vertex n)) : Set.InjOn (· % modA n) (↑(targets G) : Set ℤ) := by
  intro s hs t ht h
  obtain ⟨x, hx, rfl⟩ := target_row hs
  obtain ⟨y, hy, rfl⟩ := target_row ht
  exact congrArg (Vertex.label n) (modA_rows_distinct_away_u hx hy h)

theorem occupied_below_start (G : SimpleGraph (Vertex n)) :
    ∀ s ∈ starts G, ∀ z ∈ occupied G, z % modB n = s % modB n → z ≤ s := by
  intro s hs z hz hResid
  obtain ⟨x, y, hAdj, hx, hy, hSum⟩ := start_column hs
  have hRow (w : Vertex n) (hw : Vertex.label n w = z) : z ≤ s := by
    have h := off_hub_modB_row_offset (row := w) hx hy hAdj.ne (by
      rw [hSum, hw]
      exact hResid.symm)
    rw [hSum, hw] at h
    have hPos := modB_pos n
    omega
  rcases Finset.mem_union.mp hz with hzRow | hzCol
  · obtain ⟨w, hw⟩ := (mem_rows z).mp hzRow
    exact hRow w hw
  · obtain ⟨a, b, hAdj', he⟩ := (mem_columns G z).mp hzCol
    by_cases ha : a = .hub
    · subst a
      exact hRow b (by simpa only [Vertex.label, zero_add] using he)
    · by_cases hb : b = .hub
      · subst b
        exact hRow a (by simpa only [Vertex.label, add_zero] using he)
      · have hp := off_hub_modB_distinguishes_edges ha hb hAdj'.ne hx hy hAdj.ne
          (by rwa [he, hSum])
        have hEq := hp.sum_eq (Vertex.label n)
        change Vertex.label n a + Vertex.label n b = Vertex.label n x + Vertex.label n y at hEq
        rw [he, hSum] at hEq
        exact hEq.le

theorem occupied_below_target (G : SimpleGraph (Vertex n)) :
    ∀ t ∈ targets G, ∀ z ∈ occupied G, z % modA n = t % modA n → z ≤ t := by
  intro t ht z hz hResid
  obtain ⟨x, hx, hTarget⟩ := target_row ht
  have hRow (w : Vertex n) (hw : Vertex.label n w = z) : z ≤ t := by
    by_cases hU : w = .u
    · subst w
      have hPos := modA_gt_one n
      have htNonneg := (endpoint_row_bounds hx).1
      change -modA n = z at hw
      omega
    · have he : w = x := modA_rows_distinct_away_u hU hx (by rwa [hw, hTarget])
      subst w
      exact (hw.symm.trans hTarget).le
  rcases Finset.mem_union.mp hz with hzRow | hzCol
  · obtain ⟨w, hw⟩ := (mem_rows z).mp hzRow
    exact hRow w hw
  · obtain ⟨a, b, hAdj, he⟩ := (mem_columns G z).mp hzCol
    by_cases ha : a = .hub
    · subst a
      exact hRow b (by simpa only [Vertex.label, zero_add] using he)
    · by_cases hb : b = .hub
      · subst b
        exact hRow a (by simpa only [Vertex.label, add_zero] using he)
      · have h := off_hub_modA_row_offset (row := x) ha hb hAdj.ne (by rwa [he, hTarget])
        rw [he, hTarget] at h
        have hPos := modA_gt_one n
        omega

/-- Route the imbalance of the skeleton inside the interval stated in the manuscript. -/
theorem routing_of_tree {G : SimpleGraph (Vertex n)} (hTree : G.IsTree) :
    Nonempty (IntegerRayRouting.Routing (modA n) (modB n) (starts G) (targets G) 0
      (8 * modA n + modA n * modB n) (occupied G)) :=
  IntegerRayRouting.bounded_disjoint_ray_pairing (lt_trans (by decide) (modA_gt_one n))
    (starts G) (targets G) (occupied G) (starts_targets_card hTree) (starts_bounds G) (targets_bounds G)
    (starts_modB_inj G) (targets_modA_inj G) (occupied_below_start G) (occupied_below_target G)

end HarmoniousTrees.BoundedSkeletonResidues
