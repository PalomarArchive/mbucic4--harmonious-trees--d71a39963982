module

public import HarmoniousTrees.Compact.BridgeChain

@[expose] public section

/-! Simultaneous affine avoidance on prescribed arithmetic progressions. -/

namespace HarmoniousTrees.Compact

open scoped BigOperators

namespace AffineForm

variable {X : Type*} [Fintype X]

def progression (base : X → ℤ) (step : ℤ) (f : AffineForm X ℤ) : AffineForm X ℤ :=
  ⟨fun i => step * f.coeff i, f.eval base⟩

theorem progression_eval (base : X → ℤ) (step : ℤ) (f : AffineForm X ℤ) (a : X → ℤ) :
    (f.progression base step).eval a = f.eval (fun i => base i+step*a i) := by
  unfold progression eval
  simp only [mul_add,Finset.sum_add_distrib]
  have hSum : (∑ i, step * f.coeff i * a i) = ∑ i, f.coeff i * (step * a i) := by
    apply Finset.sum_congr rfl
    intro i _
    ring
  rw [hSum,add_assoc]

theorem progression_injective (base : X → ℤ) {step : ℤ} (hStep : step ≠ 0) :
    Function.Injective (progression base step) := by
  intro f g h
  have hc : f.coeff = g.coeff := funext (fun i =>
    mul_left_cancel₀ hStep (congrArg (fun F : AffineForm X ℤ => F.coeff i) h))
  have hh := congrArg (fun F : AffineForm X ℤ => F.constant) h
  change f.eval base = g.eval base at hh
  unfold eval at hh
  rw [hc] at hh
  exact AffineForm.ext hc (add_right_cancel hh)

end AffineForm

/-- Choose the free variables in fixed positive-length progressions while
avoiding pairwise collisions and all previous sites. -/
theorem exists_distinct_on_progressions {X F : Type*} [Fintype X] [Fintype F]
    [DecidableEq X] [DecidableEq F] (base : X → ℤ) {step : ℤ} (hStep : step ≠ 0)
    (forms : F → AffineForm X ℤ) (hInj : Function.Injective forms)
    (hMove : ∀ i, (forms i).coeff ≠ fun _ => 0) (S : Finset ℤ) :
    let N := 2*Fintype.card F*(Fintype.card F+S.card)+1
    ∃ a : X → ℤ, (∀ i, 1 ≤ a i ∧ a i ≤ (N:ℤ)) ∧
      Function.Injective (fun f => (forms f).eval (fun i => base i+step*a i)) ∧
      ∀ f, (forms f).eval (fun i => base i+step*a i) ∉ S := by
  classical
  let N := 2*Fintype.card F*(Fintype.card F+S.card)+1
  let sites : Finset (F ⊕ S) := Finset.univ
  let family : F ⊕ S → AffineForm X ℤ :=
    Sum.elim (fun f => (forms f).progression base step) (fun x => ⟨fun _ => 0,x.val⟩)
  have hInj' : Set.InjOn family (sites : Set (F ⊕ S)) := by
    rintro (i|v) _ (j|w) _ h
    · exact congrArg Sum.inl (hInj (AffineForm.progression_injective base hStep h))
    · apply False.elim
      apply hMove i
      funext x
      have hz : step*(forms i).coeff x = 0 :=
        congrArg (fun f : AffineForm X ℤ => f.coeff x) h
      exact (mul_eq_zero.mp hz).resolve_left hStep
    · apply False.elim
      apply hMove j
      funext x
      have hz : step*(forms j).coeff x = 0 :=
        congrArg (fun f : AffineForm X ℤ => f.coeff x) h.symm
      exact (mul_eq_zero.mp hz).resolve_left hStep
    · exact congrArg Sum.inr (Subtype.ext (congrArg AffineForm.constant h))
  have hCard : sites.card = Fintype.card F+S.card := by simp [sites,Fintype.card_sum]
  have hFilter (x : X) : (sites.filter (fun f => x ∈ (family f).support)).card ≤ Fintype.card F := by
    have hSub : sites.filter (fun f => x ∈ (family f).support) ⊆
        (Finset.univ : Finset F).image (Sum.inl : F → F ⊕ S) := by
      rintro (i|v) hm
      · exact Finset.mem_image.mpr ⟨i,Finset.mem_univ _,rfl⟩
      · have h := (Finset.mem_filter.mp hm).2
        simp [family] at h
    exact (Finset.card_le_card hSub).trans (Finset.card_image_le.trans_eq (by simp))
  obtain ⟨a,ha,hChosen⟩ := exists_distinct_affine_values sites family
    (fun _ => Finset.Icc 1 (N:ℤ)) hInj' (fun x => by
      rw [positive_interval_card,hCard]
      exact (Nat.mul_le_mul_right _ (Nat.mul_le_mul_left _ (hFilter x))).trans_lt (by simp [N]))
  have hE (f : F) : (family (Sum.inl f)).eval a = (forms f).eval (fun i => base i+step*a i) :=
    AffineForm.progression_eval base step (forms f) a
  have hC (v : S) : (family (Sum.inr v)).eval a = v.val := by simp [family,AffineForm.eval]
  refine ⟨a, fun x => Finset.mem_Icc.mp (ha x),?_,?_⟩
  · intro f g he
    exact Sum.inl.inj (hChosen (Finset.mem_univ _) (Finset.mem_univ _) (by
      simpa only [hE] using he))
  · intro f hb
    have he : (family (Sum.inl f)).eval a =
        (family (Sum.inr ⟨(forms f).eval (fun i => base i+step*a i),hb⟩)).eval a := by
      rw [hE,hC]
    cases hChosen (Finset.mem_univ _) (Finset.mem_univ _) he

end HarmoniousTrees.Compact
