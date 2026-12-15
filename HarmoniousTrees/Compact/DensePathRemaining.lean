module

public import HarmoniousTrees.Compact.DensePathElimination

@[expose] public section

/-! Keep the preassigned even slots separate during exceptional path repair.
They are restored to the label inventory before the final matching. -/

open Finset
open scoped Classical BigOperators

namespace HarmoniousTrees.CompactDense

open DenseExact

noncomputable section

variable {n : ℕ} [NeZero n] {S A : CyclicParts n} {qs : List (PathCharge n)}

theorem PathRepairSequence.remaining (h : PathRepairSequence qs S A) :
    (∀ i, A i ⊆ S i) ∧
    (A 0).card + qs.length = (S 0).card ∧
    (A 1).card + 5 * qs.length = (S 1).card ∧
    (A 2).card + 2 * qs.length = (S 2).card := by
  induction h with
  | done S => simp
  | take q tail S A x t hx ht hte hDistinct hInside rest ih =>
    let Y := univ.image (exceptionalInterior x q.first t q.phase 2)
    let Z := ({t,t+q.phase} : Finset (ZMod n))
    have hY : Y ⊆ S 1 := by
      intro y hy
      obtain ⟨j,_,rfl⟩ := mem_image.mp hy
      exact hInside j
    have hZ : Z ⊆ S 2 := by
      intro y hy
      rcases mem_insert.mp hy with rfl | hy
      · exact ht
      · exact (mem_singleton.mp hy).symm ▸ hte
    have hPhase : t ≠ t+q.phase := by
      intro he
      have hz : q.phase = 0 := add_left_cancel (he.symm.trans (add_zero t).symm)
      exact q.phase_nontrivial (by rw [hz,nsmul_zero])
    have hYC : Y.card = 5 := by unfold Y; rw [card_image_of_injective _ hDistinct]; simp
    have hZC : Z.card = 2 := by simp [Z,hPhase]
    obtain ⟨hSub,h₀,h₁,h₂⟩ := ih
    change (A 0).card + tail.length = ((S 0).erase x).card at h₀
    change (A 1).card + 5 * tail.length = (S 1 \ Y).card at h₁
    change (A 2).card + 2 * tail.length = (S 2 \ Z).card at h₂
    have hErase := card_erase_add_one hx
    have hRemY := card_sdiff_add_card_eq_card hY
    have hRemZ := card_sdiff_add_card_eq_card hZ
    simp only [List.length_cons]
    refine ⟨fun i => (hSub i).trans ?_, by omega, by omega, by omega⟩
    fin_cases i
    · exact erase_subset x _
    · exact sdiff_subset
    · exact sdiff_subset

def pathRestore (P : Finset (ZMod n)) (S : CyclicParts n) : CyclicParts n :=
  pathRepairLeft (S 0) (S 1 ∪ P) (S 2)

theorem PathRepairSequence.restore (h : PathRepairSequence qs S A)
    (P : Finset (ZMod n)) (hP : Disjoint (S 1) P) :
    PathRepairSequence qs (pathRestore P S) (pathRestore P A) := by
  induction h with
  | done S => exact .done _
  | take q tail S A x t hx ht hte hDistinct hInside rest ih =>
    let Y := univ.image (exceptionalInterior x q.first t q.phase 2)
    have hY : Y ⊆ S 1 := by
      intro y hy
      obtain ⟨j,_,rfl⟩ := mem_image.mp hy
      exact hInside j
    have he : (S 1 ∪ P) \ Y = (S 1 \ Y) ∪ P := by
      ext y
      have hn (hp : y ∈ P) (hy : y ∈ Y) : False := disjoint_left.mp hP (hY hy) hp
      simp only [mem_sdiff,mem_union]
      tauto
    refine .take q tail (pathRestore P S) (pathRestore P A) x t hx ht hte hDistinct
      (fun j => mem_union_left _ (hInside j)) ?_
    change PathRepairSequence tail
      (pathRepairLeft ((S 0).erase x) ((S 1 ∪ P) \ Y) (S 2 \ {t,t+q.phase})) (pathRestore P A)
    rw [he]
    exact ih (hP.mono_left sdiff_subset)

theorem PathRepairSequence.restored_sum (h : PathRepairSequence qs S A)
    (P : Finset (ZMod n)) (hP : Disjoint (S 1) P)
    (hBalance : pathResidualSum (A 0) (A 1) (A 2) =
      pathResidualSum (S 0) (S 1) (S 2) - (qs.map PathCharge.amount).sum)
    (hPaid : (qs.map PathCharge.amount).sum = pathResidualSum (S 0) (S 1 ∪ P) (S 2)) :
    pathResidualSum (A 0) (A 1 ∪ P) (A 2) = 0 := by
  rw [hPaid] at hBalance
  unfold pathResidualSum at hBalance ⊢
  rw [sum_union hP] at hBalance
  rw [sum_union (hP.mono_left (h.remaining.1 1))]
  calc
    _ = ((∑ x ∈ A 0, x) + (∑ y ∈ A 1, y) - ∑ z ∈ A 2, z) + (∑ x ∈ P, x) := by abel
    _ = 0 := by rw [hBalance]; abel

end

end HarmoniousTrees.CompactDense
