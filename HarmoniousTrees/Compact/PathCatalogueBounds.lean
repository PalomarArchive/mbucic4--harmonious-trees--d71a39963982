module

public import HarmoniousTrees.Compact.PathCatalogue
public import HarmoniousTrees.Compact.PathParameters

@[expose] public section

/-! Uniform lower bounds for compatible affine requests in the path model. -/

open Finset
open scoped BigOperators

namespace HarmoniousTrees.CompactDense

open DenseExact

noncomputable section

variable {G : Type*} [AddCommGroup G] [DecidableEq G] [Fintype G]

theorem card_suppressed_path_marks (steps colorSteps X Y Z : Finset G)
    (hL : steps.card ≤ 4) (hC : colorSteps.card ≤ 2)
    (hCount : X.card+Y.card+Z.card ≤ 10) :
    (suppressLabelMarks steps X Y).card+(suppressColorMarks colorSteps Z).card ≤ 160 := by
  have hLB : (blockingOffsets steps).card ≤ 16 :=
    (card_blockingOffsets_le steps).trans (by simpa only [pow_two] using Nat.mul_le_mul hL hL)
  have hCB : (blockingOffsets colorSteps).card ≤ 4 :=
    (card_blockingOffsets_le colorSteps).trans (by simpa only [pow_two] using Nat.mul_le_mul hC hC)
  have hX : (X.biUnion (fun x => (blockingOffsets steps).image (x+·))).card ≤ 16*X.card := by
    apply card_biUnion_le.trans
    exact (sum_le_sum (fun x (_ : x ∈ X) => card_image_le.trans hLB)).trans_eq (by simp [Nat.mul_comm])
  have hY : (Y.biUnion (fun y => steps.image (y-·))).card ≤ 4*Y.card := by
    apply card_biUnion_le.trans
    exact (sum_le_sum (fun y (_ : y ∈ Y) => card_image_le.trans hL)).trans_eq (by simp [Nat.mul_comm])
  have hZ : (suppressColorMarks colorSteps Z).card ≤ 4*Z.card := by
    unfold suppressColorMarks
    apply card_biUnion_le.trans
    exact (sum_le_sum (fun z (_ : z ∈ Z) => card_image_le.trans hCB)).trans_eq (by simp [Nat.mul_comm])
  have hSupp : (suppressLabelMarks steps X Y).card ≤ 16*X.card+4*Y.card := by
    unfold suppressLabelMarks
    exact (card_union_le _ _).trans (Nat.add_le_add hX hY)
  omega

theorem path_request_chance_lower (steps used colorSteps X Y Z : Finset G)
    (hL : steps.card ≤ 4) (hC : colorSteps.card ≤ 2) (hCount : X.card+Y.card+Z.card ≤ 10)
    (hX : Disjoint X (suppressLabelMarks steps X Y)) (hZ : Disjoint Z (suppressColorMarks colorSteps Z))
    {p qx qy qz : ℝ} (hp : 0 ≤ p) (hp' : p ≤ 1/4)
    (hx : 0 ≤ qx) (hy : 0 ≤ qy) (hz : 0 ≤ qz)
    (hx' : qx ≤ 1/4) (hy' : qy ≤ 1/4) (hz' : qz ≤ 1/4)
    (hqx : p/3 ≤ qx) (hqy : p/3 ≤ qy) (hqz : p/3 ≤ qz) :
    (3/4 : ℝ)^160*(p/3)^10 ≤
      (FiniteLaw.product (fun _ : G => pathCoinLaw qx qy qz hx hy hz hx' hy' hz')).probability
        (fun draw => X ⊆ pathStarts steps draw ∧ Y ⊆ pathModel steps used colorSteps draw 1 ∧
          Z ⊆ pathModel steps used colorSteps draw 2) := by
  let A := (suppressLabelMarks steps X Y).card
  let B := (suppressColorMarks colorSteps Z).card
  have hSupp : A+B ≤ 160 := card_suppressed_path_marks steps colorSteps X Y Z hL hC hCount
  apply LE.le.trans _ (compatible_path_demands_probability steps used colorSteps X Y Z hX hZ hx hy hz hx' hy' hz')
  calc
    _ ≤ (3/4 : ℝ)^(A+B)*(p/3)^(X.card+Y.card+Z.card) := by
      have hNeg : (3/4 : ℝ)^160 ≤ (3/4)^(A+B) :=
        pow_le_pow_of_le_one (by norm_num) (by norm_num) hSupp
      have hPos : (p/3)^10 ≤ (p/3)^(X.card+Y.card+Z.card) :=
        pow_le_pow_of_le_one (by positivity) (by linarith) hCount
      exact mul_le_mul hNeg hPos (by positivity) (by positivity)
    _ = (p/3)^X.card*(p/3)^Y.card*(p/3)^Z.card*(3/4)^A*(3/4)^B := by
      simp only [pow_add]
      ring
    _ ≤ qx^X.card*qy^Y.card*qz^Z.card*(1-qx)^A*(1-qz)^B := by
      have hNX : (3/4 : ℝ) ≤ 1-qx := by linarith
      have hNZ : (3/4 : ℝ) ≤ 1-qz := by linarith
      gcongr

end

end HarmoniousTrees.CompactDense
