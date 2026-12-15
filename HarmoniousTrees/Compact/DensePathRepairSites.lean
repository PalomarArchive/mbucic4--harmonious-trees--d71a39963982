module

public import HarmoniousTrees.Compact.PathMenuSampling

@[expose] public section

/-! The repair catalogue supplies a whole translated block of labels and up to two colours. -/

open Finset
open scoped BigOperators Classical

namespace HarmoniousTrees.CompactDense

open DenseExact

noncomputable section

set_option maxRecDepth 3000

variable {n : ℕ} [NeZero n]

def vertexPathRepairMenus (colorSteps : Finset (ZMod n)) : Finset (ZMod n × ZMod n) :=
  univ.filter fun ab => ab.1-ab.2 ∉ blockingOffsets colorSteps ∧ ab.2-ab.1 ∉ blockingOffsets colorSteps

def vertexPathRepairEvent (steps used colorSteps : Finset (ZMod n)) (ab : ZMod n × ZMod n)
    (x : ZMod n) (draw : ZMod n → PathCoin) : Prop :=
  (∀ d ∈ insert 0 steps, x+d ∈ pathModel steps used colorSteps draw 1) ∧
  x+ab.1 ∈ pathModel steps used colorSteps draw 2 ∧
  x+ab.2 ∈ pathModel steps used colorSteps draw 2

def VertexPathRepairSuccess (steps used colorSteps : Finset (ZMod n)) (p : ℝ)
    (draw : ZMod n → PathCoin) : Prop :=
  CatalogueSuccess (vertexPathRepairMenus colorSteps) (fun _ => (univ : Finset (ZMod n)))
    (vertexPathRepairEvent steps used colorSteps) (pathMenuProbability p) draw

private theorem incompatible_pair_disjoint (offsets : Finset (ZMod n)) (a b x : ZMod n)
    (h : a-b ∉ blockingOffsets offsets ∧ b-a ∉ blockingOffsets offsets) :
    Disjoint ({x+a,x+b} : Finset (ZMod n)) (suppressColorMarks offsets {x+a,x+b}) := by
  apply disjoint_left.mpr
  intro z hz hSupp
  obtain ⟨y,hy,hImage⟩ := mem_biUnion.mp hSupp
  obtain ⟨t,ht,he⟩ := mem_image.mp hImage
  have hDiff : z-y ∈ blockingOffsets offsets := by rwa [← he,add_sub_cancel_left]
  simp only [mem_insert,mem_singleton] at hz hy
  rcases hz with rfl | rfl <;> rcases hy with rfl | rfl
  · exact (mem_erase.mp hDiff).1 (sub_self _)
  · exact h.1 (by simpa only [add_sub_add_left_eq_sub] using hDiff)
  · exact h.2 (by simpa only [add_sub_add_left_eq_sub] using hDiff)
  · exact (mem_erase.mp hDiff).1 (sub_self _)

set_option maxHeartbeats 1800000 in
theorem path_vertex_repair_catalogue_failure (steps used colorSteps : Finset (ZMod n))
    (hUsed : used ⊆ steps) (hSteps : steps.card ≤ 4) (hColors : colorSteps.card ≤ 2)
    {p qx qy qz : ℝ} (hp : 0 ≤ p) (hp' : p ≤ 1/4)
    (hx : 0 ≤ qx) (hy : 0 ≤ qy) (hz : 0 ≤ qz) (hx' : qx ≤ 1/4) (hy' : qy ≤ 1/4) (hz' : qz ≤ 1/4)
    (hqx : p/3 ≤ qx) (hqy : p/3 ≤ qy) (hqz : p/3 ≤ qz) :
    (FiniteLaw.product (fun _ : ZMod n => pathCoinLaw qx qy qz hx hy hz hx' hy' hz')).probability
      (fun draw => ¬VertexPathRepairSuccess steps used colorSteps p draw) ≤
      (n : ℝ)^2*(2*Real.exp (-((n : ℝ)*(pathMenuProbability p)^2/(16*511^2)))) := by
  let μ := pathCoinLaw qx qy qz hx hy hz hx' hy' hz'
  let O := pathFootprintOffsets steps colorSteps
  let offsets (m : ZMod n × ZMod n) := insert m.1 (insert m.2 (insert 0 steps))
  let sites (m : ZMod n × ZMod n) := affineSites (offsets m) (fun _ => 1) id (fun _ => O)
  let event := vertexPathRepairEvent steps used colorSteps
  have hP₀ : 0 ≤ pathMenuProbability p := by unfold pathMenuProbability; positivity
  have hP₁ : pathMenuProbability p ≤ 1 := by
    unfold pathMenuProbability
    exact mul_le_one₀ (pow_le_one₀ (by norm_num) (by norm_num)) (by positivity) (pow_le_one₀ (by positivity) (by linarith))
  have hLocal (m : ZMod n × ZMod n) (x : ZMod n) (u v : ZMod n → PathCoin)
      (h : ∀ z ∈ sites m x, u z = v z) : event m x u ↔ event m x v := by
    have hAt (j) (hj : j ∈ offsets m) (i : Fin 3) : x+j ∈ pathModel steps used colorSteps u i ↔
        x+j ∈ pathModel steps used colorSteps v i := by
      apply path_membership_local steps used colorSteps hUsed
      intro s hs
      exact h _ (mem_biUnion.mpr ⟨j,hj,mem_image.mpr ⟨s,hs,by push_cast; simp⟩⟩)
    refine and_congr ?_ (and_congr (hAt _ (mem_insert_self _ _) 2)
      (hAt _ (mem_insert_of_mem (mem_insert_self _ _)) 2))
    exact forall_congr' fun j => forall_congr' fun hj =>
      hAt j (mem_insert_of_mem (mem_insert_of_mem hj)) 1
  have hCount (m : ZMod n × ZMod n) (x : ZMod n) :
      ((univ : Finset (ZMod n)).filter (fun y => x ∈ sites m y)).card ≤ 511 := by
    have hUse := count_affine_site_uses (offsets m) (fun _ => 1) id
      (fun _ => O) (fun _ _ => one_ne_zero) univ x
    refine hUse.trans ?_
    have hO : O.card ≤ 73 := path_footprint_offsets_card_le steps colorSteps hSteps hColors
    have hM : (offsets m).card ≤ 7 := by
      have := card_insert_le (0 : ZMod n) steps
      have := card_insert_le m.2 (insert 0 steps)
      have := card_insert_le m.1 (insert m.2 (insert 0 steps))
      unfold offsets
      omega
    calc
      _ ≤ ∑ _ ∈ offsets m, 73 := sum_le_sum (fun _ _ => by norm_num; exact hO)
      _ = (offsets m).card*73 := by simp
      _ ≤ 511 := by omega
  have hProb (m : ZMod n × ZMod n) (hm : m ∈ vertexPathRepairMenus colorSteps) (x : ZMod n) :
      pathMenuProbability p ≤ (FiniteLaw.product (fun _ : ZMod n => μ)).probability (event m x) := by
    have hCard : ({x+m.1,x+m.2} : Finset (ZMod n)).card ≤ 2 :=
      (card_insert_le _ _).trans_eq (by simp)
    have hSupp := incompatible_pair_disjoint colorSteps m.1 m.2 x (mem_filter.mp hm).2
    have hFive : ((insert 0 steps).image (x+·)).card ≤ 5 :=
      card_image_le.trans ((card_insert_le _ _).trans (Nat.add_le_add_right hSteps 1))
    refine (path_request_chance_lower steps used colorSteps ∅ ((insert 0 steps).image (x+·)) {x+m.1,x+m.2} hSteps hColors
      (by simp only [card_empty,card_singleton,zero_add]; omega) (by simp) hSupp
      hp hp' hx hy hz hx' hy' hz' hqx hqy hqz).trans ?_
    exact FiniteLaw.probability_mono _ (fun draw h => ⟨fun d hd => h.2.1 (mem_image_of_mem _ hd),
      h.2.2 (mem_insert_self _ _),h.2.2 (mem_insert_of_mem (mem_singleton_self _))⟩)
  have hN : 0 < Fintype.card (ZMod n) := by rw [ZMod.card]; exact NeZero.pos n
  have hTail := catalogue_failure_le_sum (G := ZMod n) (C := PathCoin) (J := ZMod n × ZMod n)
    μ (vertexPathRepairMenus colorSteps) (fun _ => univ) sites event
    511 (by decide) (fun m _ x _ u v h => hLocal m x u v h) (fun m _ x => hCount m x) hP₀ hP₁
    (fun m hm x _ => hProb m hm x) hN
  refine hTail.trans ?_
  have hM : ((vertexPathRepairMenus colorSteps).card : ℝ) ≤ (n : ℝ)^2 := by
    have h := card_le_card (subset_univ (vertexPathRepairMenus colorSteps))
    rw [card_univ,Fintype.card_prod,ZMod.card] at h
    exact_mod_cast (by simpa only [pow_two] using h : (vertexPathRepairMenus colorSteps).card ≤ n^2)
  rw [sum_const,nsmul_eq_mul,card_univ,ZMod.card]
  have hNReal : 0 < (n : ℝ) := by exact_mod_cast NeZero.pos n
  have hExp : ((n : ℝ)*pathMenuProbability p)^2/(16*(n : ℝ)*511^2) =
      (n : ℝ)*(pathMenuProbability p)^2/(16*511^2) := by field_simp <;> ring
  change ((vertexPathRepairMenus colorSteps).card : ℝ)*
      (2*Real.exp (-(((n : ℝ)*pathMenuProbability p)^2/(16*(n : ℝ)*511^2)))) ≤ _
  rw [hExp]
  exact mul_le_mul_of_nonneg_right hM (by positivity : 0 ≤ 2*Real.exp (-((n : ℝ)*(pathMenuProbability p)^2/(16*511^2))))

theorem fresh_path_vertex_repair (steps used colorSteps : Finset (ZMod n)) {p : ℝ}
    (draw : ZMod n → PathCoin) (hDraw : VertexPathRepairSuccess steps used colorSteps p draw)
    (a b : ZMod n) (hCompatible : (a,b) ∈ vertexPathRepairMenus colorSteps)
    (forbidden : Finset (ZMod n)) (hRoom : ((3*forbidden.card : ℕ) : ℝ) ≤ (n : ℝ)*pathMenuProbability p/2) :
    ∃ x : ZMod n, x ∈ pathModel steps used colorSteps draw 1 \ forbidden ∧
      x+a ∈ pathModel steps used colorSteps draw 2 \ forbidden ∧
      x+b ∈ pathModel steps used colorSteps draw 2 \ forbidden := by
  let C := successfulTrials univ (vertexPathRepairEvent steps used colorSteps (a,b)) draw
  have hC := hDraw (a,b) hCompatible
  change ((univ : Finset (ZMod n)).card : ℝ)*pathMenuProbability p/2 < (C.card : ℝ) at hC
  rw [card_univ,ZMod.card] at hC
  let bad := forbidden ∪ forbidden.image (fun q => q-a) ∪ forbidden.image (fun q => q-b)
  have hBad : bad.card ≤ 3*forbidden.card := by
    have h := card_union_le forbidden (forbidden.image (fun q => q-a))
    have h' := card_union_le (forbidden ∪ forbidden.image (fun q => q-a)) (forbidden.image (fun q => q-b))
    have hA : (forbidden.image (fun q => q-a)).card ≤ forbidden.card := card_image_le
    have hB : (forbidden.image (fun q => q-b)).card ≤ forbidden.card := card_image_le
    change (forbidden ∪ forbidden.image (fun q => q-a) ∪ forbidden.image (fun q => q-b)).card ≤ _
    omega
  have hStrict : bad.card < C.card := hBad.trans_lt (by exact_mod_cast hRoom.trans_lt hC)
  obtain ⟨x,hx,hFresh⟩ := exists_mem_notMem_of_card_lt_card hStrict
  obtain ⟨hY,hA,hB⟩ := ((mem_successfulTrials _ _ _ _).mp hx).2
  have hY' := hY 0 (mem_insert_self _ _)
  rw [add_zero] at hY'
  refine ⟨x,mem_sdiff.mpr ⟨hY',fun h => hFresh (mem_union_left _ (mem_union_left _ h))⟩,?_,?_⟩
  · exact mem_sdiff.mpr ⟨hA,fun h => hFresh (mem_union_left _ (mem_union_right _
        (mem_image.mpr ⟨x+a,h,add_sub_cancel_right _ _⟩)))⟩
  · exact mem_sdiff.mpr ⟨hB,fun h => hFresh (mem_union_right _
        (mem_image.mpr ⟨x+b,h,add_sub_cancel_right _ _⟩))⟩

end

end HarmoniousTrees.CompactDense
