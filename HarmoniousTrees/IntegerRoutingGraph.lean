module

public import HarmoniousTrees.IntegerRayRouting
public import HarmoniousTrees.Main

@[expose] public section

/-!
Assign the ray arrows to distinct leaves of the two chosen hubs, and account
for the labels and colours of the resulting induced graph.
-/

namespace HarmoniousTrees.IntegerRayRouting

variable {A B lo cap : ℤ} {S T : Finset ℤ} {excluded : Set ℤ}

def Routing.rowSet (R : Routing A B S T lo cap excluded) : Set ℤ :=
  {r | r ∈ R.arrows.map Prod.fst}

def Routing.colourSet (R : Routing A B S T lo cap excluded) : Set ℤ :=
  {r | r ∈ R.arrows.map Prod.snd}

theorem account (R : Routing A B S T lo cap excluded) (hA : 0 < A) (hB : 0 < B)
    (rows colours : Set ℤ) (z : ℤ)
    (hS : (S : Set ℤ) = colours \ rows) (hT : (T : Set ℤ) = (rows \ colours) \ {z})
    (hExc : rows ∪ colours ⊆ excluded) (hZ : z ∈ rows \ colours) :
    Disjoint rows R.rowSet ∧ Disjoint colours R.colourSet ∧
      ∀ x, x ∈ rows ∪ R.rowSet ↔ x = z ∨ x ∈ colours ∪ R.colourSet := by
  classical
  have hRow (x : ℤ) (hx : x ∈ R.rowSet) (h : x ∈ rows) : False := by
    have hs : x ∈ (S : Set ℤ) :=
      R.forbidden_row_is_start hA hB hx (hExc (Or.inl h))
    rw [hS] at hs
    exact hs.2 h
  have hColour (x : ℤ) (hx : x ∈ R.colourSet) (h : x ∈ colours) : False := by
    have ht : x ∈ (T : Set ℤ) :=
      R.forbidden_column_is_finish hA hB hx (hExc (Or.inr h))
    rw [hT] at ht
    exact ht.1.2 h
  have hBalance (x : ℤ) :
      (x ∈ (T : Set ℤ) ∨ x ∈ R.rowSet) ↔ (x ∈ (S : Set ℤ) ∨ x ∈ R.colourSet) := by
    simpa only [Routing.rowSet, Routing.colourSet, Set.mem_ofPred_eq, List.mem_append, Finset.mem_toList,
      Finset.mem_coe] using
      (R.arrows_balance.mem_iff (a := x))
  refine ⟨Set.disjoint_left.mpr (fun x hx hy => hRow x hy hx),
    Set.disjoint_left.mpr (fun x hx hy => hColour x hy hx), ?_⟩
  intro x
  constructor
  · rintro (hx | hx)
    · by_cases he : x = z
      · exact Or.inl he
      · by_cases hc : x ∈ colours
        · exact Or.inr (Or.inl hc)
        · have ht : x ∈ (T : Set ℤ) := by rw [hT]; exact ⟨⟨hx, hc⟩, he⟩
          rcases (hBalance x).mp (Or.inl ht) with hs | hc
          · exact Or.inr (Or.inl ((hS ▸ hs).1))
          · exact Or.inr (Or.inr hc)
    · rcases (hBalance x).mp (Or.inr hx) with hs | hc
      · exact Or.inr (Or.inl ((hS ▸ hs).1))
      · exact Or.inr (Or.inr hc)
  · rintro (rfl | hc | hc)
    · exact Or.inl hZ.1
    · by_cases hr : x ∈ rows
      · exact Or.inl hr
      · have hs : x ∈ (S : Set ℤ) := by rw [hS]; exact ⟨hc, hr⟩
        rcases (hBalance x).mpr (Or.inl hs) with ht | hr'
        · exact Or.inl ((hT ▸ ht).1.1)
        · exact Or.inr hr'
    · rcases (hBalance x).mpr (Or.inr hc) with ht | hr'
      · exact Or.inl ((hT ▸ ht).1.1)
      · exact Or.inr hr'

variable {V : Type*} {G : SimpleGraph V} {u v : V}

/-- Select a different leaf for every arrow, using the appropriate hub. -/
theorem exists_routing_leaf_assignment [Finite V] (R : Routing A B S T lo cap excluded)
    (hA : 0 < A) (hB : 0 < B) (hHubNe : u ≠ v)
    (leavesU leavesV : Finset V)
    (hU : ∀ w ∈ leavesU, IsLeafAt G w u) (hV : ∀ w ∈ leavesV, IsLeafAt G w v)
    (hCountU : (cap + 1 - lo).toNat ≤ leavesU.card)
    (hCountV : (cap + 1 - lo).toNat ≤ leavesV.card) :
    ∃ chosen : Fin R.arrows.length ↪ V,
      ∀ i, (IsLeafAt G (chosen i) u ∧ (R.arrows.get i).2 = (R.arrows.get i).1 - A ∧ chosen i ∈ leavesU) ∨
        (IsLeafAt G (chosen i) v ∧ (R.arrows.get i).2 = (R.arrows.get i).1 + B ∧ chosen i ∈ leavesV) := by
  classical
  let Positive := {i : Fin R.arrows.length // (R.arrows.get i).2 = (R.arrows.get i).1 + B}
  let Negative := {i : Fin R.arrows.length // (R.arrows.get i).2 ≠ (R.arrows.get i).1 + B}
  have hP : Fintype.card Positive ≤ leavesV.card := by
    have h := Fintype.card_le_of_embedding (Function.Embedding.subtype
      (fun i : Fin R.arrows.length => (R.arrows.get i).2 = (R.arrows.get i).1 + B))
    rw [Fintype.card_fin] at h
    exact h.trans ((R.arrows_length_le hA hB).trans hCountV)
  have hN : Fintype.card Negative ≤ leavesU.card := by
    have h := Fintype.card_le_of_embedding (Function.Embedding.subtype
      (fun i : Fin R.arrows.length => (R.arrows.get i).2 ≠ (R.arrows.get i).1 + B))
    rw [Fintype.card_fin] at h
    exact h.trans ((R.arrows_length_le hA hB).trans hCountU)
  obtain ⟨positive⟩ := Function.Embedding.nonempty_of_card_le
    (α := Positive) (β := {w : V // w ∈ leavesV}) (by simpa using hP)
  obtain ⟨negative⟩ := Function.Embedding.nonempty_of_card_le
    (α := Negative) (β := {w : V // w ∈ leavesU}) (by simpa using hN)
  let plusStep (i : Fin R.arrows.length) := (R.arrows.get i).2 = (R.arrows.get i).1 + B
  let choose (i : Fin R.arrows.length) : V :=
    if h : plusStep i then (positive ⟨i, h⟩).val else (negative ⟨i, h⟩).val
  have hDisjoint {w : V} (hu : w ∈ leavesU) (hv : w ∈ leavesV) : False :=
    hHubNe ((hU w hu).2 v (hV w hv).1).symm
  have hInj : Function.Injective choose := by
    intro i j h
    by_cases hi : plusStep i <;> by_cases hj : plusStep j
    · simp only [choose, dite_eq_left hi, dite_eq_left hj] at h
      exact congrArg Subtype.val (positive.injective (Subtype.ext h))
    · simp only [choose, dite_eq_left hi, dite_eq_right hj] at h
      exact (hDisjoint (negative ⟨j, hj⟩).property (h ▸ (positive ⟨i, hi⟩).property)).elim
    · simp only [choose, dite_eq_right hi, dite_eq_left hj] at h
      exact (hDisjoint (h ▸ (negative ⟨i, hi⟩).property) (positive ⟨j, hj⟩).property).elim
    · simp only [choose, dite_eq_right hi, dite_eq_right hj] at h
      exact congrArg Subtype.val (negative.injective (Subtype.ext h))
  refine ⟨⟨choose, hInj⟩, ?_⟩
  intro i
  by_cases hi : plusStep i
  · exact Or.inr (by simpa only [Function.Embedding.coeFn_mk, choose, dite_eq_left hi] using
      ⟨hV _ (positive ⟨i, hi⟩).property, hi, (positive ⟨i, hi⟩).property⟩)
  · have hShift := (R.arrows_moves (R.arrows.get i) (List.get_mem _ i)).resolve_left hi
    exact Or.inl (by simpa only [Function.Embedding.coeFn_mk, choose, dite_eq_right hi] using
      ⟨hU _ (negative ⟨i, hi⟩).property, hShift, (negative ⟨i, hi⟩).property⟩)

structure RoutedLabels (G : SimpleGraph V) (core : Set V) (old : core → ℤ) (missing : ℤ)
    (R : Routing A B S T lo cap excluded) (chosen : Fin R.arrows.length ↪ V) where
  label : (core ∪ Set.range chosen : Set V) → ℤ
  labels_injective : Function.Injective label
  colours_injective : HasDistinctEdgeSums (G.induce (core ∪ Set.range chosen)) label
  extends_core : ∀ w : core, label ⟨w.val, Or.inl w.property⟩ = old w
  selected_rows : ∀ i, label ⟨chosen i, Or.inr ⟨i, rfl⟩⟩ = (R.arrows.get i).1
  missing_colour : ∀ e : (G.induce (core ∪ Set.range chosen)).edgeSet, edgeSum label e.val ≠ missing
  labels_eq_colours_or_missing : ∀ x : ℤ, x ∈ Set.range label ↔
    x = missing ∨ ∃ e : (G.induce (core ∪ Set.range chosen)).edgeSet, edgeSum label e.val = x

set_option maxHeartbeats 800000 in
theorem routedLabels_of_selected_leaves (R : Routing A B S T lo cap excluded)
    (hA : 0 < A) (hB : 0 < B) (core : Set V) (u v : core)
    (old : core → ℤ) (z : ℤ)
    (hUValue : old u = -A) (hVValue : old v = B)
    (hOld : Function.Injective old) (hOldColours : HasDistinctEdgeSums (G.induce core) old)
    (hS : (S : Set ℤ) = (Set.range fun e : (G.induce core).edgeSet => edgeSum old e.val) \ Set.range old)
    (hT : (T : Set ℤ) = (Set.range old \ (Set.range fun e : (G.induce core).edgeSet =>
      edgeSum old e.val)) \ {z})
    (hz : z ∈ Set.range old \ (Set.range fun e : (G.induce core).edgeSet => edgeSum old e.val))
    (hExcluded : Set.range old ∪ (Set.range fun e : (G.induce core).edgeSet => edgeSum old e.val) ⊆ excluded)
    (chosen : Fin R.arrows.length ↪ V)
    (hChosen : ∀ i, chosen i ∉ core)
    (hChosenLeaf : ∀ i,
      (IsLeafAt G (chosen i) u.val ∧ (R.arrows.get i).2 = (R.arrows.get i).1 - A) ∨
      (IsLeafAt G (chosen i) v.val ∧ (R.arrows.get i).2 = (R.arrows.get i).1 + B)) :
    Nonempty (RoutedLabels G core old z R chosen) := by
  classical
  let X := Set.range old
  let E := Set.range (fun e : (G.induce core).edgeSet => edgeSum old e.val)
  obtain ⟨hRowsDisjoint, hColoursDisjoint, hAccount⟩ := account R hA hB X E z hS hT hExcluded hz
  let used : Set V := core ∪ Set.range chosen
  let get (i : Fin R.arrows.length) := R.arrows.get i
  let parent (i : Fin R.arrows.length) : core := if (get i).2 = (get i).1 + B then v else u
  have hLeaf (i : Fin R.arrows.length) :
      IsLeafAt G (chosen i) (parent i).val ∧ (get i).1 + old (parent i) = (get i).2 := by
    rcases hChosenLeaf i with ⟨hl, hShift⟩ | ⟨hl, hShift⟩
    · have hn : ¬ (get i).2 = (get i).1 + B := by
        change (get i).2 = (get i).1 - A at hShift
        omega
      have hPar : parent i = u := ite_eq_right hn
      exact ⟨hPar.symm ▸ hl, by
        rw [hPar, hUValue]; change (get i).2 = (get i).1 - A at hShift; omega⟩
    · have h : (get i).2 = (get i).1 + B := hShift
      have hPar : parent i = v := ite_eq_left h
      exact ⟨hPar.symm ▸ hl, by rw [hPar, hVValue, h]⟩
  let val (w : V) : ℤ := if hc : w ∈ core then old ⟨w, hc⟩
    else if hi : w ∈ Set.range chosen then (get hi.choose).1 else 0
  let label (w : used) := val w.val
  let incl (w : core) : used := ⟨w.val, Or.inl w.property⟩
  let newVertex (i : Fin R.arrows.length) : used := ⟨chosen i, Or.inr ⟨i, rfl⟩⟩
  have hOldValue (w : core) : label (incl w) = old w := by simp [label, incl, val, w.property]
  have hNewValue (i : Fin R.arrows.length) : label (newVertex i) = (get i).1 := by
    have hr : chosen i ∈ Set.range chosen := ⟨i, rfl⟩
    have he : hr.choose = i := chosen.injective hr.choose_spec
    change val (chosen i) = _
    unfold val
    rw [dite_eq_right (hChosen i), dite_eq_left hr, he]
  have hRows (i : Fin R.arrows.length) : (get i).1 ∈ R.rowSet :=
    List.mem_map.mpr ⟨get i, List.get_mem _ i, rfl⟩
  have hCols (i : Fin R.arrows.length) : (get i).2 ∈ R.colourSet :=
    List.mem_map.mpr ⟨get i, List.get_mem _ i, rfl⟩
  have hRowInj : Function.Injective (fun i : Fin R.arrows.length => (get i).1) := by
    intro i j he
    apply Fin.ext
    have hi : i.val < (R.arrows.map Prod.fst).length := by simp
    have hj : j.val < (R.arrows.map Prod.fst).length := by simp
    have hEq : (R.arrows.map Prod.fst)[i.val]'hi = (R.arrows.map Prod.fst)[j.val]'hj := by
      simpa only [List.getElem_map, get, List.get_eq_getElem] using he
    exact (R.arrows_rows_nodup hA hB).getElem_inj_iff.mp hEq
  have hColInj : Function.Injective (fun i : Fin R.arrows.length => (get i).2) := by
    intro i j he
    apply Fin.ext
    have hi : i.val < (R.arrows.map Prod.snd).length := by simp
    have hj : j.val < (R.arrows.map Prod.snd).length := by simp
    have hEq : (R.arrows.map Prod.snd)[i.val]'hi = (R.arrows.map Prod.snd)[j.val]'hj := by
      simpa only [List.getElem_map, get, List.get_eq_getElem] using he
    exact (R.arrows_columns_nodup hA hB).getElem_inj_iff.mp hEq
  have every_vertex (w : used) : (∃ a : core, incl a = w) ∨ ∃ i, newVertex i = w := by
    rcases w.property with h | ⟨i, h⟩
    · exact Or.inl ⟨⟨w.val, h⟩, rfl⟩
    · exact Or.inr ⟨i, Subtype.ext h⟩
  have hInj : Function.Injective label := by
    intro a b h
    rcases every_vertex a with ⟨u, rfl⟩ | ⟨i, rfl⟩ <;>
      rcases every_vertex b with ⟨v, rfl⟩ | ⟨j, rfl⟩
    · rw [hOldValue, hOldValue] at h
      exact congrArg incl (hOld h)
    · rw [hOldValue, hNewValue] at h
      exact (Set.disjoint_left.mp hRowsDisjoint ⟨u, h⟩ (hRows j)).elim
    · rw [hNewValue, hOldValue] at h
      exact (Set.disjoint_left.mp hRowsDisjoint ⟨v, h.symm⟩ (hRows i)).elim
    · rw [hNewValue, hNewValue] at h
      exact congrArg newVertex (hRowInj h)
  let leafEdge (i : Fin R.arrows.length) : (G.induce used).edgeSet :=
    ⟨s(newVertex i, incl (parent i)), (hLeaf i).1.1⟩
  have leafEdge_colour (i : Fin R.arrows.length) : edgeSum label (leafEdge i).val = (get i).2 := by
    change label (newVertex i) + label (incl (parent i)) = (get i).2
    rw [hNewValue, hOldValue]
    exact (hLeaf i).2
  let coreEdge (e : (G.induce core).edgeSet) : (G.induce used).edgeSet :=
    ⟨e.val.map incl, by
      rcases e with ⟨e, he⟩
      revert he
      exact e.inductionOn (fun _ _ he => he)⟩
  have coreEdge_colour (e : (G.induce core).edgeSet) :
      edgeSum label (coreEdge e).val = edgeSum old e.val := by
    change edgeSum label (e.val.map incl) = _
    rw [← edgeSum_comp]
    have he : label ∘ incl = old := funext hOldValue
    rw [he]
  have all_edges (e : (G.induce used).edgeSet) :
      (∃ e' : (G.induce core).edgeSet, coreEdge e' = e) ∨ ∃ i, leafEdge i = e := by
    have hStep (a b : used) (h : G.Adj a.val b.val) :
        (∃ e' : (G.induce core).edgeSet, coreEdge e' = ⟨s(a, b), h⟩) ∨
          ∃ i, leafEdge i = ⟨s(a, b), h⟩ := by
      rcases every_vertex a with ⟨x, rfl⟩ | ⟨i, rfl⟩
      · rcases every_vertex b with ⟨y, rfl⟩ | ⟨i, rfl⟩
        · exact Or.inl ⟨⟨s(x, y), h⟩, rfl⟩
        · have hEq : incl x = incl (parent i) := Subtype.ext ((hLeaf i).1.2 x.val h.symm)
          refine Or.inr ⟨i, Subtype.ext ?_⟩
          change s(newVertex i, incl (parent i)) = s(incl x, newVertex i)
          rw [hEq, Sym2.eq_swap]
      · have hEq : b = incl (parent i) := Subtype.ext ((hLeaf i).1.2 b.val h)
        refine Or.inr ⟨i, Subtype.ext ?_⟩
        change s(newVertex i, incl (parent i)) = s(newVertex i, b)
        rw [hEq]
    rcases e with ⟨e, he⟩
    revert he
    exact e.inductionOn hStep
  have hEdgeInj : HasDistinctEdgeSums (G.induce used) label := by
    intro e he d hd hSame
    rcases all_edges ⟨e, he⟩ with ⟨e', he'⟩ | ⟨i, hi⟩ <;>
      rcases all_edges ⟨d, hd⟩ with ⟨d', hd'⟩ | ⟨j, hj⟩
    · have heEq : (coreEdge e').val = e := congrArg Subtype.val he'
      have hdEq : (coreEdge d').val = d := congrArg Subtype.val hd'
      rw [← heEq, ← hdEq, coreEdge_colour, coreEdge_colour] at hSame
      exact heEq.symm.trans ((congrArg (Sym2.map incl) (hOldColours e'.property d'.property hSame)).trans hdEq)
    · have heEq : (coreEdge e').val = e := congrArg Subtype.val he'
      have hdEq : (leafEdge j).val = d := congrArg Subtype.val hj
      rw [← heEq, ← hdEq, coreEdge_colour, leafEdge_colour] at hSame
      exact (Set.disjoint_left.mp hColoursDisjoint ⟨e', hSame⟩ (hCols j)).elim
    · have heEq : (leafEdge i).val = e := congrArg Subtype.val hi
      have hdEq : (coreEdge d').val = d := congrArg Subtype.val hd'
      rw [← heEq, ← hdEq, leafEdge_colour, coreEdge_colour] at hSame
      exact (Set.disjoint_left.mp hColoursDisjoint ⟨d', hSame.symm⟩ (hCols i)).elim
    · have heEq : (leafEdge i).val = e := congrArg Subtype.val hi
      have hdEq : (leafEdge j).val = d := congrArg Subtype.val hj
      rw [← heEq, ← hdEq, leafEdge_colour, leafEdge_colour] at hSame
      exact heEq.symm.trans ((congrArg (fun k => (leafEdge k).val) (hColInj hSame)).trans hdEq)
  have hLabelRange (x : ℤ) : x ∈ Set.range label ↔ x ∈ X ∪ R.rowSet := by
    constructor
    · rintro ⟨w, hw⟩
      rcases every_vertex w with ⟨u, rfl⟩ | ⟨i, rfl⟩
      · exact Or.inl ⟨u, (hOldValue u).symm.trans hw⟩
      · exact Or.inr ((hNewValue i).symm.trans hw ▸ hRows i)
    · rintro (⟨w, hw⟩ | h)
      · exact ⟨incl w, (hOldValue w).trans hw⟩
      · obtain ⟨r, hr, he⟩ := List.mem_map.mp h
        obtain ⟨i, hi, hr'⟩ := List.getElem_of_mem hr
        exact ⟨newVertex ⟨i, hi⟩, (hNewValue _).trans (congrArg Prod.fst hr' |>.trans he)⟩
  have hColourRange (x : ℤ) :
      (∃ e : (G.induce used).edgeSet, edgeSum label e.val = x) ↔ x ∈ E ∪ R.colourSet := by
    constructor
    · rintro ⟨e, he⟩
      rcases all_edges e with ⟨e', rfl⟩ | ⟨i, rfl⟩
      · exact Or.inl ⟨e', (coreEdge_colour e').symm.trans he⟩
      · exact Or.inr ((leafEdge_colour i).symm.trans he ▸ hCols i)
    · rintro (⟨e, he⟩ | h)
      · exact ⟨coreEdge e, (coreEdge_colour e).trans he⟩
      · obtain ⟨r, hr, he⟩ := List.mem_map.mp h
        obtain ⟨i, hi, hr'⟩ := List.getElem_of_mem hr
        exact ⟨leafEdge ⟨i, hi⟩, (leafEdge_colour _).trans (congrArg Prod.snd hr' |>.trans he)⟩
  have hZMissing (e : (G.induce used).edgeSet) : edgeSum label e.val ≠ z := by
    intro h
    have he := (hColourRange z).mp ⟨e, h⟩
    rcases he with hE | hC
    · exact hz.2 hE
    · have ht : z ∈ (T : Set ℤ) := R.forbidden_column_is_finish hA hB hC (hExcluded (Or.inl hz.1))
      rw [hT] at ht
      exact ht.2 rfl
  refine ⟨⟨label, hInj, hEdgeInj, hOldValue, hNewValue, hZMissing, ?_⟩⟩
  intro x
  rw [hLabelRange, hAccount, ← hColourRange]

theorem exists_routed_labels [Finite V] (R : Routing A B S T lo cap excluded)
    (hA : 0 < A) (hB : 0 < B) (core : Set V) (u v : core) (hHubNe : u.val ≠ v.val)
    (old : core → ℤ) (z : ℤ)
    (hUValue : old u = -A) (hVValue : old v = B)
    (hOld : Function.Injective old) (hOldColours : HasDistinctEdgeSums (G.induce core) old)
    (hS : (S : Set ℤ) = (Set.range fun e : (G.induce core).edgeSet => edgeSum old e.val) \ Set.range old)
    (hT : (T : Set ℤ) = (Set.range old \ (Set.range fun e : (G.induce core).edgeSet =>
      edgeSum old e.val)) \ {z})
    (hz : z ∈ Set.range old \ (Set.range fun e : (G.induce core).edgeSet => edgeSum old e.val))
    (hExcluded : Set.range old ∪ (Set.range fun e : (G.induce core).edgeSet => edgeSum old e.val) ⊆ excluded)
    (leavesU leavesV : Finset V)
    (hU : ∀ w ∈ leavesU, IsLeafAt G w u.val ∧ w ∉ core)
    (hV : ∀ w ∈ leavesV, IsLeafAt G w v.val ∧ w ∉ core)
    (hCountU : (cap + 1 - lo).toNat ≤ leavesU.card)
    (hCountV : (cap + 1 - lo).toNat ≤ leavesV.card) :
    ∃ chosen : Fin R.arrows.length ↪ V, (∀ i, chosen i ∈ leavesU ∨ chosen i ∈ leavesV) ∧
      Nonempty (RoutedLabels G core old z R chosen) := by
  classical
  obtain ⟨chosen, hAssign⟩ := exists_routing_leaf_assignment R hA hB hHubNe leavesU leavesV
    (fun w hw => (hU w hw).1) (fun w hw => (hV w hw).1) hCountU hCountV
  have hMem (i) : chosen i ∈ leavesU ∨ chosen i ∈ leavesV :=
    (hAssign i).elim (fun h => Or.inl h.2.2) (fun h => Or.inr h.2.2)
  refine ⟨chosen, hMem, routedLabels_of_selected_leaves R hA hB core u v old z hUValue hVValue
    hOld hOldColours hS hT hz hExcluded chosen ?_ ?_⟩
  · intro i
    exact (hAssign i).elim (fun h => (hU _ h.2.2).2) (fun h => (hV _ h.2.2).2)
  · intro i
    exact (hAssign i).elim (fun h => Or.inl ⟨h.1, h.2.1⟩) (fun h => Or.inr ⟨h.1, h.2.1⟩)

namespace RoutedLabels

variable {core : Set V} {old : core → ℤ} {z : ℤ}
  {R : Routing A B S T lo cap excluded} {chosen : Fin R.arrows.length ↪ V}

theorem label_bounds (result : RoutedLabels G core old z R chosen)
    (hA : 0 < A) (hB : 0 < B) (lower upper : ℤ)
    (hLower : lower ≤ lo) (hUpper : cap ≤ upper) (hOld : ∀ w, old w ∈ Set.Icc lower upper)
    (w : (core ∪ Set.range chosen : Set V)) :
    result.label w ∈ Set.Icc lower upper := by
  rcases w.property with hw | ⟨i, hi⟩
  · have he : result.label w = old ⟨w.val, hw⟩ := result.extends_core ⟨w.val, hw⟩
    exact he.symm ▸ hOld _
  · have he : w = ⟨chosen i, Or.inr ⟨i, rfl⟩⟩ := Subtype.ext hi.symm
    rw [he, result.selected_rows]
    have h := R.arrows_rows_bounds hA hB (List.mem_map_of_mem (f := Prod.fst) (List.get_mem _ i))
    exact ⟨hLower.trans h.1, h.2.trans hUpper⟩

theorem selected_count {R : Routing A B S T lo cap excluded} (chosen : Fin R.arrows.length ↪ V) :
    Nat.card (Set.range chosen) = R.arrows.length := by
  rw [← Nat.card_congr (Equiv.ofInjective chosen chosen.injective), Nat.card_fin]

end RoutedLabels

end HarmoniousTrees.IntegerRayRouting
