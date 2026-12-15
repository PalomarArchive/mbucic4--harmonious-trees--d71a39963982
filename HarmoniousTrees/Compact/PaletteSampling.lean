module

public import HarmoniousTrees.Compact.PaletteRawSurvival
public import HarmoniousTrees.Compact.UniformWalk

@[expose] public section

/-! Sample the independent offset, word groups, and initial two moves. -/

namespace HarmoniousTrees.Compact

open Finset CycleTrades DenseExact TradeWalk

private theorem rotate_paired_law {A B C : Type*} [Fintype A] [Fintype B] [Fintype C]
    (a : FiniteLaw A) (b : FiniteLaw B) (c : FiniteLaw C) :
    ((a.pair b).pair c).map (fun p => ((p.2, p.1.1), p.1.2)) = (c.pair a).pair b := by
  classical
  let e : (A × B) × C ≃ (C × A) × B :=
    { toFun := fun p => ((p.2, p.1.1), p.1.2)
      invFun := fun p => ((p.1.2, p.2), p.1.1)
      left_inv := fun _ => rfl
      right_inv := fun _ => rfl }
  apply FiniteLaw.ext_weight
  intro x
  have he (p : (A × B) × C) : ((p.2, p.1.1), p.1.2) = x ↔ p = e.symm x := e.eq_symm_apply.symm
  simp_rw [FiniteLaw.map, he, sum_ite_eq', mem_univ, ite_true]
  change a.weight x.1.2 * b.weight x.2 * c.weight x.1.1 =
    c.weight x.1.1 * a.weight x.1.2 * b.weight x.2
  ring

universe u v w

variable {n : ℕ} [NeZero n] {I : Type u} {A : Type v} [Fintype I] [Fintype A]

noncomputable def paletteDrawLaw (initial : FiniteLaw I) (groups : FiniteLaw A) :
    FiniteLaw ((A × ZMod n) × (I × I)) :=
  (groups.pair (FiniteLaw.uniform (ZMod n))).pair (initial.pair initial)

def paletteDrawWord (shift : I → ZMod n) (r D : ℕ)
    (choose : A → ∀ j : Fin D, DigitPathGroup shift (r ^ j.val : ℕ))
    (draw : (A × ZMod n) × (I × I)) : List (I × I) :=
  paletteWord shift r D draw.2 draw.1.2 (choose draw.1.1)

def paletteDrawFinish (shift : I → ZMod n) (r D : ℕ)
    (choose : A → ∀ j : Fin D, DigitPathGroup shift (r ^ j.val : ℕ))
    (forward : Bool) (start : ZMod n) (draw : (A × ZMod n) × (I × I)) : ZMod n :=
  let d := shiftSum shift (paletteDrawWord shift r D choose draw)
  if forward then start + d else start - d

omit [NeZero n] [Fintype I] [Fintype A] in
theorem paletteDraw_traces (shift : I → ZMod n) (r D : ℕ)
    (choose : A → ∀ j : Fin D, DigitPathGroup shift (r ^ j.val : ℕ))
    (forward : Bool) (start : ZMod n) (draw : (A × ZMod n) × (I × I)) :
    WalkCycles.Traces Edge.source Edge.target
      (realisedWord shift (paletteDrawWord shift r D choose draw) (sideVertex forward start))
      (sideVertex forward start) (sideVertex forward (paletteDrawFinish shift r D choose forward start draw)) := by
  have h := realisedWord_traces shift (paletteDrawWord shift r D choose draw) (sideVertex forward start)
  cases forward <;> exact h

theorem paletteDraw_uniform (shift : I → ZMod n) {r D : ℕ} (hBase : n ≤ r ^ D)
    (initial : FiniteLaw I) (groups : FiniteLaw A)
    (choose : A → ∀ j : Fin D, DigitPathGroup shift (r ^ j.val : ℕ))
    (forward : Bool) (start target : ZMod n) :
    (paletteDrawLaw initial groups).probability
      (fun p => paletteDrawFinish shift r D choose forward start p = target) = 1 / (n : ℝ) := by
  let rotated := ((initial.pair initial).pair groups).pair (FiniteLaw.uniform (ZMod n))
  have hRot : (paletteDrawLaw initial groups).map (fun p => ((p.2, p.1.1), p.1.2)) = rotated :=
    rotate_paired_law groups _ (initial.pair initial)
  let finish (p : ((I × I) × A) × ZMod n) :=
    let d := shiftSum shift (paletteWord shift r D p.1.1 p.2 (choose p.1.2))
    if forward then start + d else start - d
  have hP : (paletteDrawLaw initial groups).probability
      (fun p => paletteDrawFinish shift r D choose forward start p = target) =
      rotated.probability (fun p => finish p = target) := by
    rw [← hRot, FiniteLaw.probability_map]
    rfl
  rw [hP]
  have h := paletteWord_uniform_finish shift hBase ((initial.pair initial).pair groups) Prod.fst
    (choose ∘ Prod.snd) (sideVertex forward start) target
  cases forward
  · simpa only [rotated, sideVertex, Bool.false_eq_true, ite_false, realisedFinish, Sum.inr.injEq,
      Function.comp_apply, ZMod.card, finish] using h
  · simpa only [rotated, sideVertex, ite_true, realisedFinish, Sum.inl.injEq,
      Function.comp_apply, ZMod.card, finish] using h

theorem exists_uniform_live_palette_walk {U : Type w} [Fintype U] [Nonempty U] [DecidableEq I]
    (shift : I → ZMod n) {r D : ℕ} (hr : 0 < r) (hD : 0 < D) (hBase : n ≤ r ^ D)
    (initial : FiniteLaw I) (groups : FiniteLaw A)
    (choose : A → ∀ j : Fin D, DigitPathGroup shift (r ^ j.val : ℕ))
    (forward : Bool) (rows columns : Finset (ZMod n)) (place : U → ZMod n) (start : U)
    {δ : ℝ} (hδ : 0 ≤ δ) (hSmall : (2 + 4 * (D : ℝ)) * (2 * δ) ≤ 1 / 4)
    (hLive : ∀ x, liveSite rows columns (sideVertex forward (place x)))
    (hRows : ∀ j : Fin D, ∀ x, ∑ y ∈ shiftSegment r x ((r ^ j.val : ℕ) : ZMod n),
      (if y ∈ rows then shiftAverage shift initial.weight (deletedSiteIndicator columns) y else 0) ≤ δ)
    (hColumns : ∀ j : Fin D, ∀ x, ∑ y ∈ shiftSegment r x ((r ^ j.val : ℕ) : ZMod n),
      shiftAverage (fun i => -shift i) initial.weight (deletedSiteIndicator rows) y ≤ δ) :
    let len := 2 + 4 * D * (r - 1)
    let law := paletteDrawLaw initial groups
    let raw (x : U) p := realisedWord shift (paletteDrawWord shift r D choose p) (sideVertex forward (place x))
    ∃ P : UniformLiveWalk.{w, max w u v} shift rows columns (sideVertex forward ∘ place) start (len + len),
      ∀ i x, @FiniteLaw.expect P.Sample P.finite P.law (fun p => pathLoad (P.path p) i x) ≤
        2 * (law.expect (fun p => pathLoad (raw start p) i x) +
          (∑ t, law.expect (fun p => pathLoad (raw t p) i x)) / (Fintype.card U : ℝ)) := by
  intro len law raw
  let finish (x : U) p := paletteDrawFinish shift r D choose forward (place x) p
  apply exists_uniform_live_walk shift rows columns _ (sideVertex forward) start raw finish (fun _ => law)
    (fun x p => paletteDraw_traces shift r D choose forward (place x) p)
    (fun x p => realisedWord_valid shift (paletteDrawWord shift r D choose p) (sideVertex forward (place x)))
    (fun x p => paletteWord_path_length shift hr p.2 p.1.2 (choose p.1.1) (sideVertex forward (place x)))
    (c := 1 / (n : ℝ)) (by exact one_div_pos.mpr (Nat.cast_pos.mpr (Nat.pos_of_ne_zero (NeZero.ne n))))
    (fun x y => paletteDraw_uniform shift hBase initial groups choose forward (place x) y)
  intro x
  exact (probability_dead_palette_word_le_of_incidences shift hr hD initial
    (groups.pair (FiniteLaw.uniform (ZMod n))) Prod.snd (choose ∘ Prod.fst) forward (place x)
    rows columns hδ (hLive x) hRows hColumns).trans hSmall

end HarmoniousTrees.Compact
