module

public import HarmoniousTrees.Compact.DenseRunClose

@[expose] public section

/-! Completion for every sufficiently large dense tree having few distinct leaf parents. -/

open Finset
open scoped BigOperators Classical ZMod

namespace HarmoniousTrees.CompactDense

open PathDraw DenseExact

noncomputable section

open Filter

set_option maxHeartbeats 1800000 in
set_option maxRecDepth 6500 in
theorem eventually_dense_path_branch {a b : ℝ} (ha : 0 < a) (hab : a < b) (hb' : b ≤ 1/10000) :
    ∀ᶠ n : ℕ in atTop, ∀ [_hn : NeZero n] (T : SimpleGraph (Fin n)) [DecidableRel T.Adj]
      [Fintype (skeletonVertices T)], T.IsTree →
      (n:ℝ)^(1-a) ≤ (Fintype.card (skeletonVertices T):ℝ) →
      ((denseLeafParents T).card:ℝ) ≤ (n:ℝ)^(1-2*a) →
      ∃ label : Fin n → ZMod n, IsRainbowBijection T label := by
  filter_upwards [eventually_pathBounds ha hab hb',eventually_dense_path_joint_sample (ha.trans hab) hb']
    with n hBounds hSample
  intro inst T dT fT hT hI hP
  have B : PathBounds n a b := hBounds
  have hN := Fintype.card_fin n
  have hN₁ : 1 < Fintype.card (Fin n) := by rw [hN]; exact lt_trans (by decide) B.large
  letI : Nontrivial (Fin n) := Fintype.one_lt_card_iff_nontrivial.mp hN₁
  have hpos : 0 < (n:ℝ) := by exact_mod_cast NeZero.pos n
  have hI' : 0 < Fintype.card (skeletonVertices T) := by
    exact_mod_cast (Real.rpow_pos_of_pos hpos _).trans_le hI
  obtain ⟨root⟩ := Fintype.card_pos_iff.mp hI'
  obtain ⟨H⟩ := choose_held_pair hT root
  obtain ⟨L,hForce,hC⟩ := B.toDenseBounds.layers hT hN root.val H.forced
    (H.forced_size.trans (Nat.le_add_left _ _))
  let k := denseFinalSize n b/3
  have hM : 3*k = denseFinalSize n b := by unfold k denseFinalSize; omega
  have hk : 0 < k := by
    have := B.final
    have := B.positive
    omega
  letI : NeZero k := ⟨hk.ne'⟩
  have hCard : 3*Fintype.card (Fin k) = denseFinalSize n b := by rw [Fintype.card_fin]; exact hM
  obtain ⟨P⟩ := choose_clean_runs hT root L k _ hC (B.pack _ _ hI hP)
  let R := P.region H
  have hr : root.val ∈ R := P.root_mem H root.property
  obtain ⟨old,hPart,h0,hLow⟩ := L.label_start (n := n) R hr
    ((Nat.mul_le_mul_left 2 hC).trans B.tiny)
  obtain ⟨F⟩ := L.field R P.marks hr
  obtain ⟨plan⟩ := F.exists_schedule ⟨root.val,mem_insert_self _ _⟩ hN old hLow
  have hSpace := B.toDenseBounds.quota_space hT hN hI L R P.marks F
  let p := (denseFinalSize n b:ℝ)/n
  let rate := ((∑ j, F.quota j : ℕ):ℝ)/n
  have hProb : 0 ≤ p := by dsimp only [p]; positivity
  have hRoom : rate+7*p/3+2*p ≤ 1 := by
    change rate+5*p ≤ 1 at hSpace
    linarith
  obtain ⟨d,coins,hMenu,hExact,hSize,hRepair,hStars,hFourier⟩ :=
    hSample plan.π univ plan.blocks F.quota rate (by dsimp only [rate]; positivity)
      hRoom (B.toDenseBounds.active_count hT hN L R) plan.total.le (fun i _ => plan.quota i)
  obtain ⟨out⟩ := F.sampled (b := b) hT.isAcyclic old hPart plan _ _ d coins hStars
  have hSizes : Sizes d P.marks.card (denseSlack n b) :=
    sizes B.large (by rw [P.mark_card,hCard]; exact hSize) B.window
  obtain ⟨front,pools,D,hFirst,hStar,hLoss⟩ := start_paths (d := d) hC (P.marks_sub H)
    ((P.region_card H).trans_eq hN) hSizes (fun x hx => (hFourier x hx).le) out
  have hFirstZero := (out.old _ (L.small_mem R hr)).trans h0
  obtain ⟨g,Q⟩ := P.execute H hT root.property B rfl hC hRepair front pools D old out.label
    hFirst hFirstZero hStar hLoss
  exact P.finish H hT hN root.property hForce B hCard hRepair hMenu hExact hSize Q

end

end HarmoniousTrees.CompactDense
