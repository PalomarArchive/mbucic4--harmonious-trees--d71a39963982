module

public import HarmoniousTrees.Compact.DensePathPools

@[expose] public section

/-! The four- and three-term expansions have the same starting set. Each colour start supplies two distinct sites. -/

open Finset
open scoped BigOperators Classical ZMod

namespace HarmoniousTrees.CompactDense

open DenseExact

noncomputable section

variable {n m e : ℕ} [NeZero n] {d : ZMod n → PathCoin}

namespace PathDraw

theorem count_translates {s t U : Finset (ZMod n)} {mark : ZMod n → Bool}
    (h : ∀ x ∈ s, retainedMark U mark x) (ht : t ⊆ U) :
    (translates s t).card = s.card*t.card := by
  have hA (x : ZMod n) : (t.image (x+·)).card = t.card := card_image_of_injective _ (add_right_injective _)
  unfold translates
  rw [card_biUnion]
  · simp only [hA,sum_const,smul_eq_mul]
  intro x hx y hy he
  apply disjoint_left.mpr
  intro z hz hz'
  obtain ⟨a,ha,rfl⟩ := mem_image.mp hz
  obtain ⟨b,hb,hb'⟩ := mem_image.mp hz'
  exact he (retained_translate_injective (h _ hx) (h _ hy) (ht ha) (ht hb) hb'.symm).1

theorem label_count (d : ZMod n → PathCoin) (hn : 6 < n) :
    (sample d 0).card = 3*(starts d).card ∧
    (labels d).card ≤ 4*(starts d).card + (Y d).card := by
  have h (x) (hx : x ∈ starts d) : retainedMark densePathLabelSteps (fun u => (d u).1) x :=
    (mem_filter.mp hx).2
  obtain ⟨hl,hu,_⟩ := densePathStep_cards hn
  constructor
  · change (translates (starts d) densePathUsedSteps).card = _
    rw [count_translates h densePathUsedSteps_subset,hu,mul_comm]
  · change (translates (starts d) densePathLabelSteps ∪ Y d).card ≤ _
    apply (card_union_le _ _).trans
    rw [count_translates h (Subset.refl _),hl,mul_comm]

theorem colour_count (d : ZMod n → PathCoin) (hn : 6 < n) :
    (colours d).card = 2*(Z d).card := by
  have h (x) (hx : x ∈ Z d) : retainedMark densePathColorSteps (fun u => (d u).2.2) x :=
    (mem_filter.mp hx).2
  change (translates (Z d) densePathColorSteps).card = _
  rw [count_translates h (Subset.refl _),(densePathStep_cards hn).2.2,mul_comm]

structure Sizes (d : ZMod n → PathCoin) (m e : ℕ) : Prop where
  few : (starts d).card ≤ m+e
  many : m ≤ (starts d).card+e
  rows : (labels d).card ≤ 7*m+5*e
  cols : (colours d).card ≤ 6*m+2*e
  plentiful : 6*m ≤ (colours d).card+2*e

theorem sizes (hn : 6 < n) (hSize : ∀ i, |((sample d i).card:ℝ) - ((3*m:ℕ):ℝ)| ≤ (n:ℝ)^(3/5:ℝ))
    (hE : (n:ℝ)^(3/5:ℝ) ≤ e) : Sizes d m e := by
  have hu (i) : (sample d i).card ≤ 3*m + e := by
    have hh := (abs_le.mp ((hSize i).trans hE)).2
    exact_mod_cast (show ((sample d i).card:ℝ) ≤ ((3*m:ℕ):ℝ) + e by linarith)
  have hl (i) : 3*m ≤ (sample d i).card+e := by
    have hh := (abs_le.mp ((hSize i).trans hE)).1
    exact_mod_cast (show ((3*m:ℕ):ℝ) ≤ ((sample d i).card:ℝ)+e by linarith)
  obtain ⟨h0,hr⟩ := label_count d hn
  have h2 := colour_count d hn
  have hy : (Y d).card ≤ 3*m+e := hu 1
  have hz : (Z d).card ≤ 3*m+e := hu 2
  have hz' : 3*m ≤ (Z d).card+e := hl 2
  have := hu 0
  have := hl 0
  constructor <;> omega

end PathDraw

end

end HarmoniousTrees.CompactDense
