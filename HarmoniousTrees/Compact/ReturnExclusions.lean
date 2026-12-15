module

public import HarmoniousTrees.Compact.ReturnForms

@[expose] public section

/-! Distinguish the compact return sites from the previously occupied forms. -/

namespace HarmoniousTrees.Compact

variable {Batch : Type*} [DecidableEq Batch]

def singleAxis (batch : Batch) (slope constant : ℤ) : AffineForm Batch ℤ :=
  ⟨fun x => if x = batch then slope else 0, constant⟩

def providerForm (digit : Batch → ℤ) (batch : Batch) (slope : ℤ) (shifted : Bool) (neighbour : ℤ) :
    AffineForm Batch ℤ := singleAxis batch slope
  (neighbour - if shifted then slope * digit batch else 0)

theorem providerForms_eq {digit : Batch → ℤ} {Q : ℤ} (hQ : 0 < Q) {b d : Batch}
    {u v x y : ℤ} {s t : Bool} (hU : u ≠ 0) (hV : v ≠ 0)
    (hDigit : 3 * Q ≤ |digit b|) (hx : |10 * x| ≤ Q) (hy : |10 * y| ≤ Q)
    (he : providerForm digit b u s x = providerForm digit d v t y) : b = d ∧ u = v ∧ s = t ∧ x = y := by
  have hAxis := congrArg (fun f : AffineForm Batch ℤ => f.coeff b) he
  have hbd : b = d := by
    by_contra hne
    exact hU (by simpa [providerForm, singleAxis, hne] using hAxis)
  subst d
  have huv : u = v := by simpa [providerForm, singleAxis] using hAxis
  subst v
  have hConst := congrArg AffineForm.constant he
  have hxy := abs_le.mp hx
  have hyy := abs_le.mp hy
  have hSlope : 1 ≤ |u| := by
    by_cases h : 0 ≤ u
    · rw [abs_of_nonneg h]; omega
    · rw [abs_of_neg (by omega)]; omega
  have hLarge : 3 * Q ≤ |u * digit b| := calc
    _ ≤ |digit b| := hDigit
    _ = 1 * |digit b| := (one_mul _).symm
    _ ≤ |u| * |digit b| := mul_le_mul_of_nonneg_right hSlope (abs_nonneg _)
    _ = _ := (abs_mul _ _).symm
  have hSmall : |x - y| < 3 * Q := by
    apply abs_lt.mpr
    omega
  have hSmall' : |y - x| < 3 * Q := by simpa only [abs_sub_comm] using hSmall
  cases s <;> cases t <;> simp [providerForm, singleAxis] at hConst ⊢
  · exact hConst
  · have h : u * digit b = y - x := by omega
    rw [h] at hLarge
    omega
  · have h : u * digit b = x - y := by omega
    rw [h] at hLarge
    omega
  · omega

namespace TwoDigitPath

variable {digit : Batch → ℤ} (p : TwoDigitPath digit)

theorem site_ne_even (i : Interior) {form : AffineForm Batch ℤ}
    (hEven : ∀ b, form.coeff b % 2 = 0) : p.site i ≠ form := by
  intro h
  by_cases hi : i = .last
  · have hp := (p.site_odd i p.second).mpr (Or.inr ⟨by simp [hi], rfl⟩)
    rw [h, hEven] at hp
    contradiction
  · have hp := (p.site_odd i p.first).mpr (Or.inl ⟨hi, rfl⟩)
    rw [h, hEven] at hp
    contradiction

private theorem singleAxis_odd (b x : Batch) {u c : ℤ} (hu : u = 1 ∨ u = -1) :
    (singleAxis b u c).coeff x % 2 = 1 ↔ x = b := by
  rcases hu with rfl | rfl <;> by_cases hx : x = b <;> simp [singleAxis, hx]

/-- A collision with a single odd coefficient can only occur at the first
or last interior site of a path with constant endpoints. -/
theorem site_eq_singleAxis {i : Interior} {b : Batch} {u c : ℤ} (hu : u = 1 ∨ u = -1)
    (he : p.site i = singleAxis b u c) :
    p.start.coeff = 0 ∧ p.orientation = u ∧
      ((i = .first ∧ b = p.first ∧ p.start.constant = c) ∨
      (i = .last ∧ b = p.second ∧ p.finish.constant - p.orientation * digit b = c)) := by
  have hFirst (hi : i ≠ .last) : p.first = b := by
    have hp := (p.site_odd i p.first).mpr (Or.inl ⟨hi, rfl⟩)
    rw [he, singleAxis_odd b p.first hu] at hp
    exact hp
  have hSecond (hi : i ≠ .first) : p.second = b := by
    have hp := (p.site_odd i p.second).mpr (Or.inr ⟨hi, rfl⟩)
    rw [he, singleAxis_odd b p.second hu] at hp
    exact hp
  have hi : i = .first ∨ i = .last := by
    cases i with
    | first => exact Or.inl rfl
    | last => exact Or.inr rfl
    | middle =>
      exact (p.first_ne_second ((hFirst (by decide)).trans (hSecond (by decide)).symm)).elim
  rcases hi with rfl | rfl
  · have hb := hFirst (by decide)
    subst b
    have ho : p.orientation = u := by
      have hh := congrArg (fun f : AffineForm Batch ℤ => f.coeff p.first) he
      exact (p.site_coeff_first .first (by decide)).symm.trans (hh.trans (by simp [singleAxis]))
    refine ⟨funext (fun x => ?_), ho, Or.inl ⟨rfl, rfl, ?_⟩⟩
    · have hh := congrArg (fun f : AffineForm Batch ℤ => f.coeff x) he
      by_cases hx : x = p.first <;> simpa [site, singleAxis, ho, hx] using hh
    · simpa [site, singleAxis] using congrArg AffineForm.constant he
  · have hb := hSecond (by decide)
    subst b
    have ho : p.orientation = u := by
      have hh := congrArg (fun f : AffineForm Batch ℤ => f.coeff p.second) he
      exact (p.site_coeff_second .last (by decide)).symm.trans (hh.trans (by simp [singleAxis]))
    refine ⟨funext (fun x => ?_), ho, Or.inr ⟨rfl, rfl, ?_⟩⟩
    · have hh := congrArg (fun f : AffineForm Batch ℤ => f.coeff x) he
      by_cases hx : x = p.second <;> simpa [site, singleAxis, ho, hx] using hh
    · have hh := congrArg AffineForm.constant he
      have h : p.start.constant + p.orientation * digit p.first = c := by simpa [site, singleAxis] using hh
      simp only [finish, mul_add]
      omega

private theorem shifted_not_endpoint {Q d x z u : ℤ} (hQ : 0 < Q) (hd : 3 * Q ≤ |d|)
    (hdUpper : |d| ≤ 6 * Q) (hx : |10 * x| ≤ Q) (hz : |z| ≤ 2 * Q ∨ z ≤ -40 * Q)
    (hu : u = 1 ∨ u = -1) : z ≠ x + u * d := by
  intro he
  have hx' := abs_le.mp hx
  have hb := abs_le.mp hdUpper
  rcases hu with rfl | rfl <;> simp only [one_mul, neg_one_mul] at he
  all_goals
    rcases hz with hz | hz
    · have hs := abs_le.mp hz
      by_cases hn : 0 ≤ d
      · rw [abs_of_nonneg hn] at hd
        omega
      · rw [abs_of_neg (by omega)] at hd
        omega
    · omega

/-- A constant core endpoint is small or lies far down the walk. A digit
offset cannot move a provider neighbourhood to such a point. The only
unshifted coincidences are the ones removed by the batch exclusions and the
distinctness of the old labels and colours. -/
theorem site_ne_provider {i : Interior} {b : Batch} {u neighbour Q : ℤ} {shifted : Bool}
    (hQ : 0 < Q) (hu : u = 1 ∨ u = -1) (hd : 3 * Q ≤ |digit b|) (hdUpper : |digit b| ≤ 6 * Q)
    (hSmallNeighbour : |10 * neighbour| ≤ Q)
    (hStartSize : p.start.coeff = 0 → |p.start.constant| ≤ 2 * Q ∨ p.start.constant ≤ -40 * Q)
    (hEndSize : p.start.coeff = 0 → |p.finish.constant| ≤ 2 * Q ∨ p.finish.constant ≤ -40 * Q)
    (hStartSafe : b = p.first → p.start.coeff = 0 → p.start.constant ≠ neighbour)
    (hEndSafe : b = p.second → p.start.coeff = 0 → p.finish.constant ≠ neighbour) :
    p.site i ≠ providerForm digit b u shifted neighbour := by
  intro he
  obtain ⟨hConstant, hOrientation, hCollision⟩ := p.site_eq_singleAxis hu he
  rcases hCollision with ⟨_, hb, h⟩ | ⟨_, hb, h⟩
  · cases shifted with
    | false => exact hStartSafe hb hConstant (by simpa using h)
    | true =>
      have h' : p.start.constant = neighbour + (-u) * digit b := by simpa [sub_eq_add_neg] using h
      apply shifted_not_endpoint hQ hd hdUpper hSmallNeighbour (hStartSize hConstant) ?_ h'
      rcases hu with rfl | rfl <;> norm_num
  · rw [hOrientation] at h
    cases shifted with
    | false =>
      have h' : p.finish.constant = neighbour + u * digit b := by simp at h; omega
      exact shifted_not_endpoint hQ hd hdUpper hSmallNeighbour (hEndSize hConstant) hu h'
    | true =>
      have h' : p.finish.constant = neighbour := by simp at h; omega
      exact hEndSafe hb hConstant h'

end TwoDigitPath

end HarmoniousTrees.Compact
