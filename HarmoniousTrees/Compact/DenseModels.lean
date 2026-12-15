module

public import HarmoniousTrees.Compact.LocalTrials
public import HarmoniousTrees.DenseFirstLaw
public import Mathlib.Data.ZMod.Basic

@[expose] public section

/-! The compact leaf and path sampling rules, with their translated starts. -/

open Finset
open scoped BigOperators Classical

namespace HarmoniousTrees.CompactDense

open DenseExact

noncomputable section

variable {G : Type*} [AddCommGroup G] [DecidableEq G]

def blockingOffsets (offsets : Finset G) : Finset G :=
  ((offsets ×ˢ offsets).image (fun ab => ab.1 - ab.2)).erase 0

def retainedMark (offsets : Finset G) (mark : G → Bool) (x : G) : Prop :=
  mark x = true ∧ ∀ d ∈ blockingOffsets offsets, mark (x+d) = false

def markSites (offsets : Finset G) (x : G) : Finset G :=
  insert x ((blockingOffsets offsets).image (x + ·))

theorem retainedMark_local (offsets : Finset G) (x : G) (u v : G → Bool)
    (h : ∀ y ∈ markSites offsets x, u y = v y) :
    retainedMark offsets u x ↔ retainedMark offsets v x := by
  have hx := h x (mem_insert_self _ _)
  have hd (d : G) (hd : d ∈ blockingOffsets offsets) : u (x+d) = v (x+d) :=
    h _ (mem_insert_of_mem (mem_image_of_mem _ hd))
  simp only [retainedMark, hx]
  constructor <;> rintro ⟨hu,hv⟩ <;> refine ⟨hu, ?_⟩ <;> intro d hOff
  · exact (hd d hOff).symm.trans (hv d hOff)
  · exact (hd d hOff).trans (hv d hOff)

theorem retained_translate_injective {offsets : Finset G} {mark : G → Bool} {x y d e : G}
    (hx : retainedMark offsets mark x) (hy : retainedMark offsets mark y)
    (hd : d ∈ offsets) (he : e ∈ offsets) (hSum : x+d = y+e) :
    x = y ∧ d = e := by
  have hMove : x+(d-e) = y := by rw [← add_sub_assoc, hSum, add_sub_cancel_right]
  by_cases hde : d=e
  · exact ⟨by simpa [hde] using hSum, hde⟩
  · have hm : d-e ∈ blockingOffsets offsets := mem_erase.mpr ⟨sub_ne_zero.mpr hde,
      mem_image.mpr ⟨(d,e), mem_product.mpr ⟨hd,he⟩, rfl⟩⟩
    have hFalse := hx.2 (d-e) hm
    rw [hMove, hy.1] at hFalse
    contradiction

theorem card_markSites (offsets : Finset G) (x : G) :
    (markSites offsets x).card = 1 + (blockingOffsets offsets).card := by
  have hx : x ∉ (blockingOffsets offsets).image (x + ·) := by
    rintro h
    obtain ⟨y, hy, he⟩ := mem_image.mp h
    have hZero : y = 0 := by simpa only [add_eq_left] using he
    exact (mem_erase.mp hy).1 hZero
  rw [markSites, card_insert_of_notMem hx, card_image_of_injective _ (add_right_injective x), Nat.add_comm]

/-- Density of an isolated start after the independent marking step. -/
theorem retainedMark_density [Fintype G] (offsets : Finset G) (x : G)
    (q : ℝ) (hq : 0 ≤ q) (hq' : q ≤ 1/4) :
    (FiniteLaw.product (fun _ : G => bernoulliLaw q hq hq')).probability
        (fun mark => retainedMark offsets mark x) =
      q * (1-q)^(blockingOffsets offsets).card := by
  let μ := bernoulliLaw q hq hq'
  let around := (blockingOffsets offsets).image (x + ·)
  have hx : x ∉ around := by
    rintro h
    obtain ⟨d, hd, he⟩ := mem_image.mp h
    exact (mem_erase.mp hd).1 (by simpa only [add_eq_left] using he)
  let test (y : G) (c : Bool) : Prop := c = decide (y=x)
  have hEvent : (fun mark => retainedMark offsets mark x) =
      (fun mark : G → Bool => ∀ y ∈ insert x around, test y (mark y)) := by
    funext mark
    apply propext
    constructor
    · rintro ⟨hMark,hOff⟩ y hy
      rcases mem_insert.mp hy with rfl | hy
      · exact (by simpa [test] using hMark)
      · obtain ⟨d,hd,rfl⟩ := mem_image.mp hy
        have hne : x+d ≠ x := by simpa only [ne_eq, add_eq_left] using (mem_erase.mp hd).1
        simpa [test, hne] using hOff d hd
    · intro h
      refine ⟨by simpa [test] using h x (mem_insert_self _ _), ?_⟩
      intro d hd
      have hne : x+d ≠ x := by simpa only [ne_eq,add_eq_left] using (mem_erase.mp hd).1
      simpa [test, hne] using h (x+d) (mem_insert_of_mem (mem_image_of_mem _ hd))
  change (FiniteLaw.product (fun _ : G => μ)).probability _ = _
  rw [hEvent, product_probability_on_sites, prod_insert hx]
  simp_rw [test, FiniteLaw.probability_atom]
  have hFactors : (∏ y ∈ around, μ.weight (decide (y=x))) = ∏ _y ∈ around, (1-q) := by
    apply prod_congr rfl
    intro y hy
    have hne : y ≠ x := fun he => hx (he ▸ hy)
    simp [hne, μ, bernoulliLaw, bernoulliWeight]
  rw [hFactors, prod_const]
  have hAround : around.card = (blockingOffsets offsets).card :=
    card_image_of_injective _ (add_right_injective x)
  rw [hAround]
  simp [μ, bernoulliLaw, bernoulliWeight]

variable [Fintype G]

def leafModel (draw : G → Fin 3) : Triple G :=
  ![sampledSet (· = 1) draw, sampledSet (· = 2) draw, sampledSet (· = 2) draw]

abbrev PathCoin := Bool × Bool × Bool

def pathCoinLaw (qx qy qz : ℝ) (hx : 0 ≤ qx) (hy : 0 ≤ qy) (hz : 0 ≤ qz)
    (hx' : qx ≤ 1/4) (hy' : qy ≤ 1/4) (hz' : qz ≤ 1/4) : FiniteLaw PathCoin :=
  (bernoulliLaw qx hx hx').pair ((bernoulliLaw qy hy hy').pair (bernoulliLaw qz hz hz'))

def pathStarts (steps : Finset G) (draw : G → PathCoin) : Finset G :=
  univ.filter (retainedMark steps (fun x => (draw x).1))

def translates (starts steps : Finset G) : Finset G :=
  starts.biUnion (fun x => steps.image (x + ·))

def pathModel (labelSteps actualSteps colorSteps : Finset G) (draw : G → PathCoin) : Triple G :=
  let starts := pathStarts labelSteps draw
  ![translates starts actualSteps,
    univ.filter (fun y => (draw y).2.1 = true ∧ y ∉ translates starts labelSteps),
    univ.filter (retainedMark colorSteps (fun z => (draw z).2.2))]

theorem mem_translated_starts (steps offsets : Finset G) (draw : G → PathCoin) (x : G) :
    x ∈ translates (pathStarts steps draw) offsets ↔
      ∃ d ∈ offsets, retainedMark steps (fun y => (draw y).1) (x-d) := by
  simp only [translates, pathStarts, mem_biUnion, mem_filter, mem_univ, true_and, mem_image]
  constructor
  · rintro ⟨y,hy,d,hd,rfl⟩
    exact ⟨d,hd,by simpa only [add_sub_cancel_right] using hy⟩
  · rintro ⟨d,hd,h⟩
    exact ⟨x-d,h,d,hd,sub_add_cancel x d⟩

def pathFootprintOffsets (labelSteps colorSteps : Finset G) : Finset G :=
  insert 0 (blockingOffsets colorSteps ∪ labelSteps.biUnion
    (fun d => (insert 0 (blockingOffsets labelSteps)).image (fun u => u-d)))

theorem path_membership_local (labelSteps actualSteps colorSteps : Finset G)
    (hActual : actualSteps ⊆ labelSteps) (x : G) (i : Fin 3) (a b : G → PathCoin)
    (hAgree : ∀ u ∈ pathFootprintOffsets labelSteps colorSteps, a (x+u) = b (x+u)) :
    x ∈ pathModel labelSteps actualSteps colorSteps a i ↔ x ∈ pathModel labelSteps actualSteps colorSteps b i := by
  have hX (d : G) (hd : d ∈ labelSteps) :
      retainedMark labelSteps (fun y => (a y).1) (x-d) ↔
      retainedMark labelSteps (fun y => (b y).1) (x-d) := by
    apply retainedMark_local
    intro y hy
    have hOffset : ∀ u ∈ insert 0 (blockingOffsets labelSteps),
        u-d ∈ pathFootprintOffsets labelSteps colorSteps := by
      intro u hu
      exact mem_insert_of_mem (mem_union_right _ (mem_biUnion.mpr ⟨d,hd,mem_image_of_mem _ hu⟩))
    rcases mem_insert.mp hy with h | hy
    · subst y
      have hA := congrArg Prod.fst (hAgree (0-d) (hOffset 0 (mem_insert_self _ _)))
      simpa only [zero_sub, ← sub_eq_add_neg] using hA
    · obtain ⟨u,hu,rfl⟩ := mem_image.mp hy
      have hA := congrArg Prod.fst (hAgree (u-d) (hOffset u (mem_insert_of_mem hu)))
      simpa only [show x+(u-d) = x-d+u by abel] using hA
  have hZ : retainedMark colorSteps (fun y => (a y).2.2) x ↔
      retainedMark colorSteps (fun y => (b y).2.2) x := by
    apply retainedMark_local
    intro y hy
    rcases mem_insert.mp hy with h | hy
    · subst y
      have hA := congrArg (fun z : PathCoin => z.2.2) (hAgree 0 (mem_insert_self _ _))
      simpa only [add_zero] using hA
    · obtain ⟨d,hd,rfl⟩ := mem_image.mp hy
      exact congrArg (fun z : PathCoin => z.2.2) (hAgree d (mem_insert_of_mem (mem_union_left _ hd)))
  have hT (D : Finset G) (hD : D ⊆ labelSteps) :
      x ∈ translates (pathStarts labelSteps a) D ↔ x ∈ translates (pathStarts labelSteps b) D := by
    simp only [mem_translated_starts]
    exact exists_congr (fun d => and_congr_right (fun hd => hX d (hD hd)))
  have hY : a x = b x := by simpa only [add_zero] using hAgree 0 (mem_insert_self _ _)
  fin_cases i
  · exact hT actualSteps hActual
  · change x ∈ univ.filter (fun y => (a y).2.1 = true ∧
      y ∉ translates (pathStarts labelSteps a) labelSteps) ↔ x ∈ univ.filter (fun y => (b y).2.1 = true ∧
      y ∉ translates (pathStarts labelSteps b) labelSteps)
    simp only [mem_filter,mem_univ,true_and]
    exact and_congr (congrArg (fun z : PathCoin => z.2.1 = true) hY).to_iff
      (not_congr (hT labelSteps Subset.rfl))
  · change x ∈ univ.filter (retainedMark colorSteps (fun z => (a z).2.2)) ↔
      x ∈ univ.filter (retainedMark colorSteps (fun z => (b z).2.2))
    simpa only [mem_filter,mem_univ,true_and] using hZ

end

end HarmoniousTrees.CompactDense
