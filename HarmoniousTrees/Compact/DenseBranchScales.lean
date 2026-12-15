module

public import HarmoniousTrees.Compact.DenseCorePaths
public import HarmoniousTrees.Compact.JointSamplingScales

@[expose] public section

/-! Exact integer room for choosing the dense leaf and path reserves. -/

open Finset Filter
open scoped Topology

namespace HarmoniousTrees.CompactDense

open Compact

noncomputable section

theorem eventually_dense_power_gap (C : ℝ) {x y : ℝ} (hxy : x < y) :
    ∀ᶠ n : ℕ in atTop, C*(n : ℝ)^x ≤ (n : ℝ)^y := by
  have hN := (tendsto_natCast_atTop_atTop : Tendsto (fun n : ℕ => (n : ℝ)) atTop atTop)
  filter_upwards [((tendsto_rpow_atTop (sub_pos.mpr hxy)).comp hN).eventually (eventually_ge_atTop C),
    eventually_ge_atTop (1 : ℕ)] with n hn hLarge
  have hp : 0 < (n : ℝ) := by exact_mod_cast (show 0<n by omega)
  change C ≤ (n : ℝ)^(y-x) at hn
  calc
    _ ≤ (n : ℝ)^(y-x)*(n : ℝ)^x := mul_le_mul_of_nonneg_right hn (Real.rpow_nonneg hp.le x)
    _ = _ := by rw [← Real.rpow_add hp,show y-x+x=y by ring]

theorem eventually_leaf_reserve_room {a b : ℝ} (ha : 0 < a) (hb : 2*a < b) (hb' : b ≤ 1/10000) :
    ∀ᶠ n : ℕ in atTop, ∀ P : ℕ, (n : ℝ)^(1-2*a) ≤ P → denseFinalSize n b+2 ≤ P := by
  have hb₀ : 0 < b := by linarith
  filter_upwards [eventually_dense_final_size hb₀ hb',
    eventually_dense_power_gap 2 (show 1-b < 1-2*a by linarith),
    eventually_dense_power_gap 4 (show 0 < 1-2*a by linarith),eventually_ge_atTop (1 : ℕ)] with n hM hGap hMin hn
  intro P hP
  have hPos : 0 < (n : ℝ) := by exact_mod_cast (show 0<n by omega)
  rw [Real.rpow_zero,mul_one] at hMin
  have h := hM.2.1
  suffices ((denseFinalSize n b : ℕ) : ℝ)+2 ≤ (P : ℝ) by exact_mod_cast this
  linarith

theorem eventually_path_reserve_room {a b : ℝ} (ha : 0 < a) (hb : a < b) (hb' : b ≤ 1/10000) :
    ∀ᶠ n : ℕ in atTop, ∀ I P : ℕ, (n : ℝ)^(1-a) ≤ I → (P : ℝ) ≤ (n : ℝ)^(1-2*a) →
      81*(denseFinalSize n b/3)+50*(P+1) ≤ I := by
  have hb₀ : 0 < b := ha.trans hb
  filter_upwards [eventually_dense_final_size hb₀ hb',
    eventually_dense_power_gap 243 (show 1-b < 1-a by linarith),
    eventually_dense_power_gap 150 (show 1-2*a < 1-a by linarith),
    eventually_dense_power_gap 150 (show 0 < 1-a by linarith),eventually_ge_atTop (1 : ℕ)] with n hM hGap hParents hMin hn
  intro I P hI hP
  have hSmall : ((denseFinalSize n b/3 : ℕ) : ℝ) ≤ (denseFinalSize n b : ℝ) :=
    by exact_mod_cast Nat.div_le_self (denseFinalSize n b) 3
  have h := hM.2.1
  rw [Real.rpow_zero,mul_one] at hMin
  suffices 81*((denseFinalSize n b/3 : ℕ) : ℝ)+50*((P : ℝ)+1) ≤ (I : ℝ) by exact_mod_cast this
  linarith

theorem eventually_pack_dense_core_paths {a b : ℝ} (ha : 0 < a) (hb : a < b) (hb' : b ≤ 1/10000) :
    ∀ᶠ n : ℕ in atTop, ∀ (T : SimpleGraph (Fin n)) [DecidableRel T.Adj] [Fintype (skeletonVertices T)],
      T.IsTree → (n : ℝ)^(1-a) ≤ (Fintype.card (skeletonVertices T) : ℝ) →
      ((denseLeafParents T).card : ℝ) ≤ (n : ℝ)^(1-2*a) →
      ∃ root : skeletonVertices T, ∃ (P : ParentDepth (skeletonVertices T))
        (ends : Finset (skeletonVertices T)), P.root=root ∧ ends.card=denseFinalSize n b/3 ∧
        P.admissibleEnds 8 ends ∧ ∀ v ∈ ends, ∀ w ∈ P.segment 8 v, T.degree w.val=2 ∧ w ≠ root := by
  filter_upwards [eventually_path_reserve_room ha hb hb',eventually_ge_atTop (1 : ℕ)] with n hRoom hn
  intro T _ _ hTree hI hP
  have hp : 0 < (n : ℝ) := by exact_mod_cast (show 0<n by omega)
  have hPos : 0 < Fintype.card (skeletonVertices T) := by exact_mod_cast (Real.rpow_pos_of_pos hp _).trans_le hI
  obtain ⟨root⟩ := Fintype.card_pos_iff.mp hPos
  let P := ParentDepth.ofTree (skeleton_isTree hTree root.property) root
  obtain ⟨ends,hCard,hAd,hInner⟩ := pack_dense_core_paths T hTree root (denseFinalSize n b/3) (hRoom _ _ hI hP)
  exact ⟨root,P,ends,rfl,hCard,hAd,fun v hv w hw => ⟨(hInner v hv w hw).2.1,(hInner v hv w hw).2.2⟩⟩

end

end HarmoniousTrees.CompactDense
