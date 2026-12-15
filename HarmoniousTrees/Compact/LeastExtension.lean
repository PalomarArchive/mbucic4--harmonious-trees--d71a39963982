module

public import HarmoniousTrees.Compact.Interval

@[expose] public section

/-! Add one exposed child while preserving the least-label gap. -/

namespace HarmoniousTrees.Compact

structure LeastExtension (A B z upper p : ℤ) where
  child : ℤ
  least : ℤ
  arrows : List (ℤ × ℤ)
  moves : ∀ e ∈ arrows, e.2 = e.1+B ∨ e.2 = e.1-A
  moves_nonzero : ∀ e ∈ arrows, e.2-e.1 ≠ 0
  nodup : (child :: arrows.map Prod.fst).Nodup
  fresh : ∀ x ∈ child :: arrows.map Prod.fst, x < z ∨ upper < x
  lower : z-|p| ≤ least
  old_lower : least ≤ z
  new_bounds : ∀ x ∈ child :: arrows.map Prod.fst, least ≤ x ∧ x ≤ upper+|p|+A*B+1
  uses : (arrows.length : ℤ) ≤ |p|+A*B
  balance : (least :: (child+p) :: arrows.map Prod.snd).Perm (z :: child :: arrows.map Prod.fst)

theorem exists_least_extension {A B z upper p : ℤ} (hOrder : z ≤ upper)
    (hAB : 0 ≤ A*B)
    (hPath : ∀ r d : ℤ, 0 ≤ d → Nonempty (IntervalPath A B r d)) :
    Nonempty (LeastExtension A B z upper p) := by
  classical
  by_cases hp : 0 < p
  · refine ⟨⟨z-p,z-p,[],by simp,by simp,by simp,?_,?_,by omega,?_,?_,?_⟩⟩
    · intro x hx
      have he : x = z-p := by simpa using hx
      exact Or.inl (by omega)
    · rw [abs_of_pos hp]
    · intro x hx
      have he : x = z-p := by simpa using hx
      rw [he,abs_of_pos hp]
      omega
    · simpa using add_nonneg (abs_nonneg p) hAB
    · change ([z-p,z-p+p] : List ℤ).Perm [z,z-p]
      rw [sub_add_cancel]
      exact List.Perm.swap _ _ _
  · let d := -p
    let r := upper+d+A*B+1
    have hD : 0 ≤ d := by dsimp [d]; omega
    obtain ⟨P⟩ := hPath r d hD
    have hBottom : upper < r-P.width := by
      have h := P.width_upper
      dsimp [r]
      omega
    have hr : upper < r := by dsimp [r]; omega
    have hpAbs : |p| = d := abs_of_nonpos (by omega)
    have hLast : P.vertices.dropLast ++ [r] = P.vertices :=
      List.dropLast_append_getLast? _ P.last
    have hLastNew : r ∉ P.vertices.dropLast := by
      have hN := P.nodup
      rw [← hLast,List.nodup_append] at hN
      exact fun hh => hN.2.2 r hh r (by simp) rfl
    refine ⟨⟨r,z,P.arrows,P.arrows_moves,P.arrow_nonzero,?_,?_,?_,le_rfl,?_,?_,?_⟩⟩
    · rw [P.rows]
      exact List.nodup_cons.mpr ⟨hLastNew,P.nodup.sublist (List.dropLast_sublist _)⟩
    · intro x hx
      rw [P.rows] at hx
      rcases List.mem_cons.mp hx with rfl | hx
      · exact Or.inr hr
      · exact Or.inr (hBottom.trans_le (P.inside x (List.dropLast_sublist _ |>.subset hx)).1)
    · have := abs_nonneg p
      omega
    · intro x hx
      rw [P.rows] at hx
      have hL : upper < x ∧ x ≤ r := by
        rcases List.mem_cons.mp hx with rfl | hx
        · exact ⟨hr,le_rfl⟩
        · have he := P.inside x (List.dropLast_sublist _ |>.subset hx)
          exact ⟨hBottom.trans_le he.1,he.2⟩
      exact ⟨hOrder.trans hL.1.le,hL.2.trans (by simp [r,hpAbs])⟩
    · rw [hpAbs]
      exact P.length_le.trans P.width_upper
    · have h := P.balance.symm.cons z
      simpa only [show r-d = r+p by dsimp [d]; ring] using h

theorem exists_least_extension_coprime {A B z upper p : ℤ} (hOrder : z ≤ upper)
    (hA : 0 < A) (hB : 0 < B) (hCop : IsCoprime A B) :
    Nonempty (LeastExtension A B z upper p) :=
  exists_least_extension hOrder (mul_nonneg hA.le hB.le)
    (fun _ _ h => interval_path hA hB hCop h)

theorem exists_least_extension_unit {z upper p : ℤ} (hOrder : z ≤ upper) :
    Nonempty (LeastExtension 0 1 z upper p) :=
  exists_least_extension hOrder (by simp) (fun _ _ h => unit_interval_path h)

theorem LeastExtension.apply_to_rows {A B z upper p : ℤ} (L : LeastExtension A B z upper p)
    {oldRows oldColours : List ℤ} (hN : oldRows.Nodup)
    (hOld : (z :: oldColours).Perm oldRows) (hRange : ∀ x ∈ oldRows, z ≤ x ∧ x ≤ upper) :
    (oldRows ++ L.child :: L.arrows.map Prod.fst).Nodup ∧
      (L.least :: oldColours ++ (L.child+p) :: L.arrows.map Prod.snd).Perm
        (oldRows ++ L.child :: L.arrows.map Prod.fst) := by
  constructor
  · refine List.nodup_append.mpr ⟨hN,L.nodup,?_⟩
    intro x hx y hy he
    subst y
    obtain ⟨hLow,hHigh⟩ := hRange x hx
    exact (L.fresh x hy).elim (not_lt_of_ge hLow) (not_lt_of_ge hHigh)
  · have h := L.balance.append_left oldColours
    have hSwap : (L.least :: oldColours ++ (L.child+p) :: L.arrows.map Prod.snd).Perm
        (oldColours ++ L.least :: (L.child+p) :: L.arrows.map Prod.snd) := List.perm_middle.symm
    have hSwap' : (oldColours ++ z :: L.child :: L.arrows.map Prod.fst).Perm
        (z :: oldColours ++ L.child :: L.arrows.map Prod.fst) := List.perm_middle
    have hFinal := hOld.append_right (L.child :: L.arrows.map Prod.fst)
    exact hSwap.trans (h.trans (hSwap'.trans (by simpa only [List.cons_append] using hFinal)))

end HarmoniousTrees.Compact
