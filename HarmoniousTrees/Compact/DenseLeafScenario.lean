module

public import HarmoniousTrees.Compact.DenseSetup
public import HarmoniousTrees.Compact.DenseLeafGeometry

@[expose] public section

/-! A single sample and one sequence of matchings complete the dense leaf case for either choice of exponent. -/

open Finset
open scoped BigOperators Classical ZMod

namespace HarmoniousTrees.CompactDense

open DenseExact

noncomputable section

open Filter

set_option maxHeartbeats 1300000 in
set_option maxRecDepth 3000 in
theorem eventually_leaf_frame_rainbow {a b : ℝ} (ha : 0 < a) (hab : a < b) (hb' : b ≤ 1/10000) :
    ∀ᶠ n : ℕ in atTop, ∀ [_hn : NeZero n] (T : SimpleGraph (Fin n)) [DecidableRel T.Adj]
      [Fintype (skeletonVertices T)], T.IsTree → (n:ℝ)^(1-a) ≤ (Fintype.card (skeletonVertices T):ℝ) →
      ∀ (r v : Fin n) (G : LeafFrame T r v (denseFinalSize n b)) (c : Bool) (k : ℕ),
        T.degree v ≤ heldLeafSlopeLimit n b → (k:ℝ) ≤ (n:ℝ)^(1-50*(100*b)) →
        (c = true → ∀ x ∈ G.marks, T.Adj r x) →
        (c = false → ∀ u, (G.marks.filter (T.Adj u)).card ≤ k) →
        ∃ label : Fin n → ZMod n, IsRainbowBijection T label := by
  have hb := ha.trans hab
  filter_upwards [eventually_denseBounds ha hab hb',eventually_dense_leaf_joint_sample hb hb',
    eventually_dense_held_leaf_scale hb hb'] with n hBounds hSample hHeld
  intro inst T dT fT hT hI r v G c k hv hk hCommon hMarks
  have H : DenseBounds n a b := hBounds
  have hN := Fintype.card_fin n
  obtain ⟨L,hForce,hC⟩ := H.layers hT hN r (T.neighborFinset v)
    (by rw [T.card_neighborFinset_eq_degree]; omega)
  obtain ⟨f,hPart,h0,hLow⟩ := L.label_start (n := n) G.region G.root
    ((Nat.mul_le_mul_left 2 hC).trans H.tiny)
  obtain ⟨F⟩ := L.field G.region G.marks G.root
  obtain ⟨P⟩ := F.exists_schedule ⟨r,mem_insert_self _ _⟩ hN f hLow
  have hSpace := H.quota_space hT hN hI L G.region G.marks F
  let p := (denseFinalSize n b:ℝ)/n
  let rate := ((∑ j, F.quota j : ℕ):ℝ)/n
  have hp : 0 ≤ p := by dsimp only [p]; positivity
  have hR : rate + 2*p + (if c then 2*p else p) ≤ 1 := by
    change rate + 5*p ≤ 1 at hSpace
    split <;> linarith
  obtain ⟨draw,coins,_,hExact,hSize,hDraw,hStar,hFourier⟩ :=
    hSample c P.π univ P.blocks F.quota rate (by dsimp only [rate]; positivity)
      hR (H.active_count hT hN L G.region) P.total.le (fun i _ => P.quota i)
  obtain ⟨U⟩ := F.sampled (b := b) hT.isAcyclic f hPart P _ _ draw coins hStar
  have hSize' : G.marks.card ≤ (leafModel draw 0).card + denseSlack n b := by
    rw [G.mark_size]
    have h := (abs_le.mp ((hSize 0).trans H.window)).1
    exact_mod_cast (show (denseFinalSize n b:ℝ) ≤ ((leafModel draw 0).card:ℝ) + denseSlack n b by linarith)
  obtain ⟨W⟩ := make_leaf_start (draw := draw) (c := c) hT.isAcyclic G.root G.mark_sub
    hC h0 hCommon hSize' (fun x hx => (hFourier x hx).le) U
  have hK : ((max (denseM n b) k:ℕ):ℝ) ≤ (n:ℝ)^(1-50*(100*b)) := by
    rw [Nat.cast_max]
    exact max_le H.stage.low hk
  have hBudget : ((150*denseSlack n b:ℕ):ℝ) ≤ (n:ℝ)^(1-20*b) := by
    push_cast
    linarith [H.repairs,Nat.cast_nonneg (α := ℝ) (denseSlack n b)]
  have hRoom := (hHeld p H.prob.1 H.prob.2).2 _ hBudget
  exact G.dispatch hT hN L hForce hC W H.stage (le_max_left _ _) hK
    (fun hc u => (hMarks hc u).trans (le_max_right _ _)) hv H.slope H.positive
    hDraw hRoom hExact hSize H.window (by
      push_cast
      linarith [H.close,H.window,Nat.cast_nonneg (α := ℝ) (denseSlack n b)])

end

end HarmoniousTrees.CompactDense
