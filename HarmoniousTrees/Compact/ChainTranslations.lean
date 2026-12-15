module

public import HarmoniousTrees.Compact.OpenWalk
public import HarmoniousTrees.Compact.BridgeChain
public import HarmoniousTrees.ParentSchedule

@[expose] public section

/-! Translate each closed shift chain to fresh sites without changing its
edge shifts or its neutral colour balance. -/

namespace HarmoniousTrees.Compact

open RootedChains
open scoped BigOperators

theorem output_translate (x w : ℤ) (steps : List ℤ) :
    output Int.add (x+w) steps = x+output Int.add w steps := by
  induction steps generalizing w with
  | nil => rfl
  | cons d rest ih =>
    change output Int.add ((x+w)+d) rest = x+output Int.add (w+d) rest
    rw [add_assoc,ih]

theorem labels_translate (x w : ℤ) (steps : List ℤ) :
    labels Int.add (x+w) steps = (labels Int.add w steps).map (x+·) := by
  induction steps generalizing w with
  | nil => rfl
  | cons d rest ih =>
    change (x+w) :: labels Int.add ((x+w)+d) rest =
      (x+w) :: (labels Int.add (w+d) rest).map (x+·)
    rw [add_assoc,ih]

theorem exists_fresh_translate (sites : List ℤ) (S : Finset ℤ) :
    ∃ x : ℤ, 0 < x ∧ x ≤ ((sites.length*S.card+1 : ℕ) : ℤ) ∧
      ∀ v ∈ sites, x+v ∉ S := by
  classical
  let bad := sites.toFinset.biUnion (fun v => S.image (fun u => u-v))
  have hBad : bad.card ≤ sites.length*S.card := calc
    _ ≤ ∑ v ∈ sites.toFinset, (S.image (fun u => u-v)).card := Finset.card_biUnion_le
    _ ≤ ∑ _ ∈ sites.toFinset, S.card := Finset.sum_le_sum fun _ _ => Finset.card_image_le
    _ = sites.toFinset.card*S.card := by simp
    _ ≤ _ := Nat.mul_le_mul_right _ (List.toFinset_card_le sites)
  obtain ⟨x,hx,hBound,hFresh⟩ := exists_fresh_positive bad
    (N := sites.length*S.card+1) (by omega)
  refine ⟨x,hx,hBound,?_⟩
  intro v hv hu
  exact hFresh (Finset.mem_biUnion.mpr
    ⟨v,List.mem_toFinset.mpr hv,Finset.mem_image.mpr ⟨x+v,hu,Int.add_sub_cancel _ _⟩⟩)

theorem abs_output_le {steps : List ℤ} {w Q : ℤ} (hSteps : ∀ d ∈ steps, |d| ≤ Q) :
    |output Int.add w steps| ≤ |w| + (steps.length : ℤ)*Q := by
  induction steps generalizing w with
  | nil => simp [output]
  | cons d rest ih =>
    have hh := ih (w := w+d) (fun a ha => hSteps a (List.mem_cons_of_mem _ ha))
    have hTriangle := abs_add_le w d
    have hd := hSteps d (by simp)
    change |output Int.add (w+d) rest| ≤ |w| + ((rest.length+1 : ℕ) : ℤ)*Q
    simp only [Nat.cast_add,Nat.cast_one,add_mul,one_mul]
    linarith

theorem abs_chain_labels_le {steps : List ℤ} {w Q v : ℤ} (hQ : 0 ≤ Q)
    (hSteps : ∀ d ∈ steps, |d| ≤ Q) (hv : v ∈ labels Int.add w steps) :
    |v| ≤ |w| + (steps.length : ℤ)*Q := by
  induction steps generalizing w with
  | nil => simp [labels] at hv
  | cons d rest ih =>
    have hs : 0 ≤ ((rest.length : ℤ)+1)*Q := by positivity
    simp only [List.length_cons,Nat.cast_add,Nat.cast_one]
    rcases List.mem_cons.mp hv with rfl | hv
    · linarith
    · have h := ih (w := w+d) (fun a ha => hSteps a (List.mem_cons_of_mem _ ha)) hv
      have hTriangle := abs_add_le w d
      have hd := hSteps d (by simp)
      rw [add_mul,one_mul]
      linarith

theorem exists_fresh_closed_chain (S : Finset ℤ) {steps : List ℤ} {w Q : ℤ}
    (hClosed : output Int.add w steps = w) (hUnique : (labels Int.add w steps).Nodup)
    (hQ : 0 ≤ Q) (hSteps : ∀ d ∈ steps, |d| ≤ Q) :
    ∃ x : ℤ, 0 < x ∧ (labels Int.add x steps).Nodup ∧
      (colours Int.add x steps).Perm (labels Int.add x steps) ∧
      ∀ v ∈ labels Int.add x steps, v ∉ S ∧
        |v| ≤ ((steps.length*S.card+1 : ℕ) : ℤ)+(steps.length : ℤ)*Q := by
  have hZ : output Int.add 0 steps = 0 := by
    have h := output_translate w 0 steps
    rw [add_zero,hClosed] at h
    omega
  have hLabels := labels_translate w 0 steps
  rw [add_zero] at hLabels
  have h0 : (labels Int.add 0 steps).Nodup := List.Nodup.of_map (w+·) (hLabels ▸ hUnique)
  obtain ⟨x,hx,hSize,hFresh⟩ := exists_fresh_translate (labels Int.add 0 steps) S
  have hX : output Int.add x steps = x := by
    simpa only [add_zero,hZ] using output_translate x 0 steps
  have hL : labels Int.add x steps = (labels Int.add 0 steps).map (x+·) := by
    simpa only [add_zero] using labels_translate x 0 steps
  refine ⟨x,hx,?_,closed_chain_colours_perm _ _ _ hX,?_⟩
  · rw [hL]
    exact h0.map (fun _ _ => add_left_cancel)
  intro v hv
  rw [hL] at hv
  obtain ⟨u,hu,rfl⟩ := List.mem_map.mp hv
  have hMag := abs_chain_labels_le hQ hSteps hu
  have hTriangle := abs_add_le x u
  rw [abs_of_pos hx] at hTriangle
  simp only [chain_labels_length] at hSize
  simp only [abs_zero,zero_add] at hMag
  exact ⟨hFresh u hu,by linarith⟩

end HarmoniousTrees.Compact
