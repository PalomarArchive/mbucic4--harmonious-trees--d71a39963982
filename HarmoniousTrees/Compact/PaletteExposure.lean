module

public import HarmoniousTrees.Compact.QuartetBatch
public import HarmoniousTrees.Main

@[expose] public section

/-! Extending an actual partial rainbow labelling by an independent batch. -/

namespace HarmoniousTrees.Compact

open Finset DenseExact

variable {V G : Type*} [DecidableEq V] [AddCommGroup G] [Fintype G] [DecidableEq G]

def RainbowOn (T : SimpleGraph V) (sites : Finset V) (label : V → G) : Prop :=
  Set.InjOn label (sites : Set V) ∧
  ∀ ⦃u v x y⦄, u ∈ sites → v ∈ sites → x ∈ sites → y ∈ sites → T.Adj u v → T.Adj x y →
    label u + label v = label x + label y → s(u, v) = s(x, y)

omit [DecidableEq V] [Fintype G] [DecidableEq G] in
theorem RainbowOn.induced {T : SimpleGraph V} {sites : Finset V} {label : V → G}
    (h : RainbowOn T sites label) :
    Function.Injective (fun x : sites => label x.val) ∧
      HasDistinctEdgeSums (T.induce (sites : Set V)) (fun x => label x.val) := by
  refine ⟨fun x y he => Subtype.ext (h.1 x.property y.property he), ?_⟩
  intro e he f hf hEq
  induction e using Sym2.inductionOn with
  | _ x y =>
    induction f using Sym2.inductionOn with
    | _ u v =>
      have hc : label x.val + label y.val = label u.val + label v.val := hEq
      have hImage := h.2 x.property y.property u.property v.property he hf hc
      rcases (Sym2.mk_eq_mk_iff (p := (x.val, y.val)) (q := (u.val, v.val))).mp hImage with hSame | hReverse
      · have hx : x = u := Subtype.ext (congrArg Prod.fst hSame)
        have hy : y = v := Subtype.ext (congrArg Prod.snd hSame)
        rw [hx, hy]
      · have hx : x = v := Subtype.ext (congrArg Prod.fst hReverse)
        have hy : y = u := Subtype.ext (congrArg Prod.snd hReverse)
        rw [hx, hy, Sym2.eq_swap]

omit [Fintype G] in
theorem RainbowOn.lift_embedding {U : Type*} [DecidableEq U] {S : SimpleGraph U} {T : SimpleGraph V}
    {sites : Finset U} {label : U → G} (h : RainbowOn S sites label) (place : U ↪ V)
    (hAdj : ∀ x y, T.Adj (place x) (place y) → S.Adj x y) :
    ∃ target : V → G, RainbowOn T (sites.map place) target ∧ ∀ x, target (place x) = label x := by
  classical
  let target (x : V) := if h : ∃ u, place u = x then label h.choose else 0
  have hAt (x : U) : target (place x) = label x := by
    have he : ∃ u, place u = place x := ⟨x, rfl⟩
    simp only [target, dite_eq_left he, place.injective he.choose_spec]
  refine ⟨target, ⟨?_, ?_⟩, hAt⟩
  · intro x hx y hy he
    obtain ⟨u, hu, rfl⟩ := mem_map.mp hx
    obtain ⟨v, hv, rfl⟩ := mem_map.mp hy
    rw [hAt, hAt] at he
    exact congrArg place (h.1 hu hv he)
  · intro a b u v ha hb hu hv hab huv he
    obtain ⟨a₀, ha₀, hA⟩ := mem_map.mp ha
    obtain ⟨b₀, hb₀, hB⟩ := mem_map.mp hb
    obtain ⟨u₀, hu₀, hU⟩ := mem_map.mp hu
    obtain ⟨v₀, hv₀, hV⟩ := mem_map.mp hv
    subst a
    subst b
    subst u
    subst v
    simp only [hAt] at he
    exact congrArg (Sym2.map place) (h.2 ha₀ hb₀ hu₀ hv₀ (hAdj _ _ hab) (hAdj _ _ huv) he)

abbrev BatchEdges (T : SimpleGraph V) (old new : Finset V) :=
  {z : new × old // T.Adj z.1.val z.2.val}

def batchOldColours (T : SimpleGraph V) [DecidableRel T.Adj] (old : Finset V) (label : V → G) : Finset G :=
  (((old ×ˢ old).filter (fun p => T.Adj p.1 p.2)).image (fun p => label p.1 + label p.2))

omit [Fintype G] [DecidableEq V] in
theorem batchOldColours_map {U : Type*} [DecidableEq U] {S : SimpleGraph U} [DecidableRel S.Adj]
    {T : SimpleGraph V} [DecidableRel T.Adj] (sites : Finset U) (place : U ↪ V) (label : U → G) (target : V → G)
    (hAdj : ∀ x y, T.Adj (place x) (place y) ↔ S.Adj x y)
    (hAt : ∀ x, target (place x) = label x) :
    batchOldColours T (sites.map place) target = batchOldColours S sites label := by
  ext c
  constructor
  · intro hc
    obtain ⟨⟨u, v⟩, hp, hcol⟩ := mem_image.mp hc
    obtain ⟨hm, hadj⟩ := mem_filter.mp hp
    obtain ⟨hu, hv⟩ := mem_product.mp hm
    obtain ⟨x, hx, rfl⟩ := mem_map.mp hu
    obtain ⟨y, hy, rfl⟩ := mem_map.mp hv
    exact mem_image.mpr ⟨(x, y), mem_filter.mpr ⟨mem_product.mpr ⟨hx, hy⟩, (hAdj x y).mp hadj⟩,
      by simpa only [hAt] using hcol⟩
  · intro hc
    obtain ⟨⟨x, y⟩, hp, hcol⟩ := mem_image.mp hc
    obtain ⟨hm, hadj⟩ := mem_filter.mp hp
    obtain ⟨hx, hy⟩ := mem_product.mp hm
    exact mem_image.mpr ⟨(place x, place y), mem_filter.mpr
      ⟨mem_product.mpr ⟨mem_map_of_mem _ hx, mem_map_of_mem _ hy⟩, (hAdj x y).mpr hadj⟩,
      by simpa only [hAt] using hcol⟩

def extendQuartet (new : Finset V) (slot : new ↪ Fin 4) (label : V → G) (d : G)
    (p : G × G × G) (v : V) : G :=
  if h : v ∈ new then quartet d p (slot ⟨v, h⟩) else label v

/-- A graph-facing rejection step. Each introduced edge has one old endpoint,
and its colour test is among the tests of the quartet law. -/
theorem exists_palette_batch_extension (T : SimpleGraph V) [DecidableRel T.Adj]
    (old new : Finset V) (hDisjoint : Disjoint old new)
    (hIndependent : ∀ u ∈ new, ∀ v ∈ new, ¬ T.Adj u v)
    (slot : new ↪ Fin 4) (label : V → G) (hOld : RainbowOn T old label) (d : G)
    (hBudget : 2 * (4 * (old.image label).card + Fintype.card (BatchEdges T old new) *
      (batchOldColours T old label).card + 16 + (Fintype.card (BatchEdges T old new)) ^ 2) ≤ Fintype.card G) :
    ∃ law : FiniteLaw (G × G × G),
      (∀ p, 0 < law.weight p → RainbowOn T (old ∪ new) (extendQuartet new slot label d p)) ∧
      ∀ f : G × G × G → ℝ, (∀ p, 0 ≤ f p) →
        law.expect f ≤ 2 * (FiniteLaw.uniform (G × G × G)).expect f := by
  classical
  let E := BatchEdges T old new
  let edgeSlot (e : E) := slot e.val.1
  let edgeOffset (e : E) := label e.val.2.val
  have hPair (e f : E) (hSlot : edgeSlot e = edgeSlot f) (hOffset : edgeOffset e = edgeOffset f) : e = f := by
    refine Subtype.ext (Prod.ext (slot.injective hSlot) (Subtype.ext ?_))
    exact hOld.1 e.val.2.property f.val.2.property hOffset
  obtain ⟨law, hSupports, hLoad⟩ := exists_quartet_batch_law (old.image label)
    (batchOldColours T old label) edgeSlot edgeOffset d hPair hBudget
  refine ⟨law, ?_, hLoad⟩
  intro p hp
  obtain ⟨hQuartet, hLabel, hEdges, hColour⟩ := hSupports p hp
  let f := extendQuartet new slot label d p
  have hAtOld {v : V} (hv : v ∈ old) : f v = label v := by
    have hn : v ∉ new := fun h => (disjoint_left.mp hDisjoint) hv h
    simp [f, extendQuartet, hn]
  have hAtNew {v : V} (hv : v ∈ new) : f v = quartet d p (slot ⟨v, hv⟩) := by
    simp [f, extendQuartet, hv]
  have hDifferent {v w : V} (hv : v ∈ old) (hw : w ∈ new) : f v ≠ f w := by
    rw [hAtOld hv, hAtNew hw]
    intro he
    apply hLabel (slot ⟨w, hw⟩)
    rw [← he]
    exact mem_image.mpr ⟨v, hv, rfl⟩
  change RainbowOn T (old ∪ new) f
  constructor
  · intro v hv w hw he
    rcases mem_union.mp hv with hv | hv <;> rcases mem_union.mp hw with hw | hw
    · exact hOld.1 hv hw (by simpa only [hAtOld hv, hAtOld hw] using he)
    · exact (hDifferent hv hw he).elim
    · exact (hDifferent hw hv he.symm).elim
    · rw [hAtNew hv, hAtNew hw] at he
      exact congrArg Subtype.val (slot.injective (hQuartet he))
  · intro u v x y hu hv hx hy huv hxy hEq
    have classify {a b : V} (ha : a ∈ old ∪ new) (hb : b ∈ old ∪ new) (hab : T.Adj a b) :
        (a ∈ old ∧ b ∈ old) ∨
          ∃ e : E, s(a, b) = s(e.val.1.val, e.val.2.val) ∧
            f a + f b = quartet d p (edgeSlot e) + edgeOffset e := by
      rcases mem_union.mp ha with ha | ha <;> rcases mem_union.mp hb with hb | hb
      · exact Or.inl ⟨ha, hb⟩
      · let e : E := ⟨(⟨b, hb⟩, ⟨a, ha⟩), hab.symm⟩
        refine Or.inr ⟨e, Sym2.eq_swap, ?_⟩
        simp only [hAtOld ha, hAtNew hb, edgeSlot, edgeOffset, e, add_comm]
      · let e : E := ⟨(⟨a, ha⟩, ⟨b, hb⟩), hab⟩
        exact Or.inr ⟨e, rfl, congrArg₂ (· + ·) (hAtNew ha) (hAtOld hb)⟩
      · exact (hIndependent a ha b hb hab).elim
    have oldColour {a b : V} (ha : a ∈ old) (hb : b ∈ old) (hab : T.Adj a b) :
        f a + f b ∈ batchOldColours T old label := by
      rw [hAtOld ha, hAtOld hb]
      exact mem_image.mpr ⟨(a, b), mem_filter.mpr ⟨mem_product.mpr ⟨ha, hb⟩, hab⟩, rfl⟩
    rcases classify hu hv huv with ⟨hu₀, hv₀⟩ | ⟨e, he, hNewE⟩ <;>
      rcases classify hx hy hxy with ⟨hx₀, hy₀⟩ | ⟨g, hg, hNewG⟩
    · exact hOld.2 hu₀ hv₀ hx₀ hy₀ huv hxy (by simpa only [hAtOld hu₀, hAtOld hv₀, hAtOld hx₀, hAtOld hy₀] using hEq)
    · exact (hColour g (hNewG ▸ hEq ▸ oldColour hu₀ hv₀ huv)).elim
    · exact (hColour e (hNewE ▸ hEq.symm ▸ oldColour hx₀ hy₀ hxy)).elim
    · have same : e = g := by
        apply hEdges
        change quartet d p (edgeSlot e) + edgeOffset e = quartet d p (edgeSlot g) + edgeOffset g
        rwa [← hNewE, ← hNewG]
      subst g
      exact he.trans hg.symm

omit [DecidableEq V] in
theorem card_batchEdges_le (T : SimpleGraph V) [DecidableRel T.Adj] (old new : Finset V)
    {L : ℕ} (hDegree : ∀ u : new, Fintype.card {v : old // T.Adj u.val v.val} ≤ L) :
    Fintype.card (BatchEdges T old new) ≤ new.card * L := by
  classical
  let e : BatchEdges T old new ≃ Σ u : new, {v : old // T.Adj u.val v.val} :=
    { toFun := fun p => ⟨p.val.1, ⟨p.val.2, p.property⟩⟩
      invFun := fun p => ⟨(p.1, p.2.val), p.2.property⟩
      left_inv := fun _ => rfl
      right_inv := fun _ => rfl }
  rw [Fintype.card_congr e, Fintype.card_sigma]
  calc
    _ ≤ ∑ _u : new, L := sum_le_sum (fun u _ => hDegree u)
    _ = _ := by simp

omit [DecidableEq V] [Fintype G] in
theorem card_batchOldColours_le (T : SimpleGraph V) [DecidableRel T.Adj] (hT : T.IsAcyclic)
    (old : Finset V) (label : V → G) : (batchOldColours T old label).card ≤ old.card := by
  classical
  rcases old.eq_empty_or_nonempty with h | h
  · simp [h, batchOldColours]
  let U := T.induce (old : Set V)
  let _ : Nonempty (old : Set V) := ⟨⟨h.choose, h.choose_spec⟩⟩
  let colours := U.edgeFinset.image (edgeSum (label ∘ Subtype.val))
  have hSub : batchOldColours T old label ⊆ colours := by
    intro c hc
    obtain ⟨⟨u, v⟩, hPair, rfl⟩ := mem_image.mp hc
    obtain ⟨huv, hEdge⟩ := mem_filter.mp hPair
    have hu := (mem_product.mp huv).1
    have hv := (mem_product.mp huv).2
    exact mem_image.mpr ⟨s(⟨u, hu⟩, ⟨v, hv⟩), U.mem_edgeFinset.mpr hEdge, rfl⟩
  have hCount : U.edgeFinset.card ≤ old.card := by
    have hForest := (hT.induce (old : Set V)).ncard_edgeSet_add_one_le_card
    rw [← Set.ncard_coe_finset, SimpleGraph.coe_edgeFinset]
    have hCard : Nat.card (old : Set V) = old.card := Set.ncard_coe_finset old
    rw [hCard] at hForest
    change U.edgeSet.ncard + 1 ≤ old.card at hForest
    omega
  exact (card_le_card hSub).trans (card_image_le.trans hCount)

end HarmoniousTrees.Compact
