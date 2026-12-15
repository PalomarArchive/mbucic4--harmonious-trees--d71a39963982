module

public import HarmoniousTrees.Compact.NeutralBridge

@[expose] public section

/-! The length adjustment for neutral bridges by two opposite halving paths. -/

namespace HarmoniousTrees.Compact

theorem bridge_length_decomposition {r : ℕ} (hr : 53 ≤ r) :
    ∃ m j : ℕ, 3 ≤ m ∧ j ≤ 10 ∧ r = 11*m + 2*j := by
  let j := (6*r) % 11
  have hDiv := Nat.mod_add_div (6*r) 11
  have hj : j ≤ 10 := by
    have h := Nat.mod_lt (6*r) (by decide : 0 < 11)
    omega
  have hPar : (r - 2*j) % 11 = 0 := by
    have h := hDiv
    change j + 11*((6*r)/11) = 6*r at h
    omega
  let m := (r - 2*j)/11
  have hm := Nat.mod_add_div (r-2*j) 11
  rw [hPar,zero_add] at hm
  change 11*m = r-2*j at hm
  exact ⟨m,j,by omega,hj,by omega⟩

def halvingPath (x : ℤ) : ℕ → List ℤ
  | 0 => [x]
  | j+1 => ((-2 : ℤ)^(j+1)*x) :: halvingPath x j

@[simp] theorem halvingPath_length (x : ℤ) (j : ℕ) :
    (halvingPath x j).length = j+1 := by induction j <;> simp [halvingPath, *]

@[simp] theorem halvingPath_head (x : ℤ) (j : ℕ) :
    (halvingPath x j).head? = some ((-2 : ℤ)^j*x) := by cases j <;> simp [halvingPath]

@[simp] theorem halvingPath_last (x : ℤ) (j : ℕ) :
    (halvingPath x j).getLast? = some x := by
  induction j with
  | zero => rfl
  | succ j ih => simp [halvingPath, List.getLast?_cons, ih]

theorem halvingPath_cons_tail (x : ℤ) (j : ℕ) :
    ((-2 : ℤ)^j*x) :: (halvingPath x j).tail = halvingPath x j := by
  cases j <;> simp [halvingPath]

theorem halvingPath_snoc (x : ℤ) (j : ℕ) :
    (halvingPath x j).dropLast ++ [x] = halvingPath x j :=
  List.dropLast_append_getLast? _ (by simp)

theorem halvingPath_map_neg (x : ℤ) (j : ℕ) :
    (halvingPath x j).map Neg.neg = halvingPath (-x) j := by
  induction j with
  | zero => rfl
  | succ j ih => simp [halvingPath,ih,mul_neg]

theorem halvingPath_colours (x : ℤ) (j : ℕ) :
    pathSums (halvingPath x j) = (halvingPath (-x) j).tail := by
  induction j with
  | zero => rfl
  | succ j ih =>
    have hx := halvingPath_cons_tail x j
    rw [halvingPath,← hx]
    simp only [pathSums]
    rw [hx, ih]
    change _ = halvingPath (-x) j
    calc
      _ = ((-2 : ℤ)^j * (-x)) :: (halvingPath (-x) j).tail := by
        congr 1
        rw [pow_succ]
        ring
      _ = _ := halvingPath_cons_tail (-x) j

def scaleCoeffs (j : ℕ) : Finset ℤ :=
  ((Finset.range (j+1)).image (fun k => (-2 : ℤ)^k)) ∪
    ((Finset.range (j+1)).image (fun k => -((-2 : ℤ)^k)))

theorem scaleCoeffs_nonzero (j : ℕ) : 0 ∉ scaleCoeffs j := by
  rw [scaleCoeffs,Finset.mem_union]
  simp

theorem scaleCoeffs_card (j : ℕ) : (scaleCoeffs j).card ≤ 2 * (j+1) := by
  apply (Finset.card_union_le _ _).trans
  have hA := Finset.card_image_le (s := Finset.range (j+1)) (f := fun k => (-2 : ℤ)^k)
  have hB := Finset.card_image_le (s := Finset.range (j+1)) (f := fun k => -((-2 : ℤ)^k))
  rw [Finset.card_range] at hA hB
  omega

theorem halvingPath_vals (x : ℤ) (j : ℕ) :
    ∀ y ∈ halvingPath x j, ∃ k ≤ j, (-2 : ℤ)^k * x = y := by
  induction j with
  | zero => simp [halvingPath]
  | succ j ih =>
    intro y hy
    rcases List.mem_cons.mp hy with hh | hh
    · exact ⟨j+1,le_rfl,hh.symm⟩
    · obtain ⟨k, hk,he⟩ := ih y hh
      exact ⟨k,by omega,he⟩

theorem mem_halvingPath_iff {x y : ℤ} {j : ℕ} :
    y ∈ halvingPath x j ↔ ∃ k ≤ j, (-2 : ℤ)^k*x = y := by
  refine ⟨halvingPath_vals x j y,?_⟩
  rintro ⟨k,hk,rfl⟩
  induction j with
  | zero =>
    have hk' : k = 0 := by omega
    subst k
    simp [halvingPath]
  | succ j ih =>
    by_cases he : k = j+1
    · subst k
      exact List.mem_cons_self
    · exact List.mem_cons_of_mem _ (ih (by omega))

theorem halvingPath_nodup {x : ℤ} (hx : x ≠ 0) (j : ℕ) : (halvingPath x j).Nodup := by
  induction j with
  | zero => simp [halvingPath]
  | succ j ih =>
    rw [halvingPath,List.nodup_cons]
    refine ⟨?_,ih⟩
    intro h
    obtain ⟨k,hk,he⟩ := halvingPath_vals x j _ h
    have he' : (-2 : ℤ)^k = (-2 : ℤ)^(j+1) := mul_right_cancel₀ hx he
    have hAbs := congrArg abs he'
    simp only [abs_pow,abs_neg,show |(2 : ℤ)| = 2 by norm_num] at hAbs
    have hLess : (2 : ℤ)^k < 2^(j+1) := pow_lt_pow_right₀ (by norm_num) (by omega)
    exact hLess.ne hAbs

theorem opposite_halvingPaths_disjoint {x : ℤ} (hx : x ≠ 0) (j : ℕ) :
    ∀ a ∈ halvingPath x j, ∀ b ∈ halvingPath (-x) j, a ≠ b := by
  intro a ha b hb hab
  obtain ⟨i,hi,rfl⟩ := halvingPath_vals x j a ha
  obtain ⟨k,hk,rfl⟩ := halvingPath_vals (-x) j b hb
  rw [mul_neg,← neg_mul] at hab
  have hCanc := mul_right_cancel₀ hx hab
  have hAbs := congrArg abs hCanc
  simp only [abs_neg,abs_pow,abs_neg,show |(2 : ℤ)| = 2 by norm_num] at hAbs
  have hid : i = k := (pow_right_strictMono₀ (by norm_num : (1 : ℤ) < 2)).injective hAbs
  subst k
  have hNe : (-2 : ℤ)^i ≠ 0 := pow_ne_zero _ (by norm_num)
  omega

theorem exists_fresh_scale (coeff forbidden : Finset ℤ) (hCoeff : 0 ∉ coeff) :
    ∃ x : ℤ, 1 ≤ x ∧ x ≤ ((coeff.card * forbidden.card + 1 : ℕ) : ℤ) ∧
      ∀ a ∈ coeff, a*x ∉ forbidden := by
  classical
  let options := Finset.Icc 1 ((coeff.card * forbidden.card + 1 : ℕ) : ℤ)
  let excluded := coeff.biUnion (fun a => options.filter (fun x => a*x ∈ forbidden))
  have hOne (a : ℤ) (ha : a ∈ coeff) :
      (options.filter (fun x => a*x ∈ forbidden)).card ≤ forbidden.card := by
    apply Finset.card_le_card_of_injOn (a*·)
    · exact fun x hx => (Finset.mem_filter.mp hx).2
    · exact fun _ _ _ _ h => mul_left_cancel₀ (fun he => hCoeff (he ▸ ha)) h
  have hCount : excluded.card ≤ coeff.card * forbidden.card :=
    Finset.card_biUnion_le.trans ((Finset.sum_le_sum hOne).trans_eq (by simp))
  have hSize : options.card = coeff.card * forbidden.card + 1 := by
    change (Finset.Icc 1 ((coeff.card * forbidden.card + 1 : ℕ) : ℤ)).card = _
    rw [Int.card_Icc, add_sub_cancel_right, Int.toNat_natCast]
  obtain ⟨x,hx,he⟩ : ∃ x ∈ options, x ∉ excluded := by
    by_contra! hNone
    have h := Finset.card_le_card hNone
    omega
  refine ⟨x,(Finset.mem_Icc.mp hx).1,(Finset.mem_Icc.mp hx).2,?_⟩
  intro a ha h
  exact he (Finset.mem_biUnion.mpr ⟨a,ha,Finset.mem_filter.mpr ⟨hx,h⟩⟩)

/-- The two inserted paths are disjoint, all their positions are fresh,
and their colours exchange their noninitial labels. -/
theorem exists_opposite_halving_paths (j : ℕ) (forbidden : Finset ℤ) :
    ∃ x : ℤ, 0 < x ∧ x ≤ ((2*(j+1)*forbidden.card+1 : ℕ) : ℤ) ∧
      (halvingPath x j ++ halvingPath (-x) j).Nodup ∧
      (∀ y ∈ halvingPath x j ++ halvingPath (-x) j, y ∉ forbidden) ∧
      (pathSums (halvingPath x j) ++ pathSums (halvingPath (-x) j)).Perm
        ((halvingPath x j).tail ++ (halvingPath (-x) j).tail) := by
  obtain ⟨x,hx,hBound,hFresh⟩ := exists_fresh_scale (scaleCoeffs j) forbidden (scaleCoeffs_nonzero j)
  have hx' : 0 < x := by omega
  refine ⟨x,hx',hBound.trans ?_,List.nodup_append.mpr ⟨halvingPath_nodup hx'.ne' j,
      halvingPath_nodup (neg_ne_zero.mpr hx'.ne') j,opposite_halvingPaths_disjoint hx'.ne' j⟩,?_,?_⟩
  · exact_mod_cast Nat.add_le_add_right (Nat.mul_le_mul_right forbidden.card (scaleCoeffs_card j)) 1
  · intro y hy
    rcases List.mem_append.mp hy with h | h
    · obtain ⟨k,hk,rfl⟩ := halvingPath_vals x j _ h
      exact hFresh _ (Finset.mem_union_left _ (Finset.mem_image_of_mem _ (Finset.mem_range.mpr (by omega))))
    · obtain ⟨k,hk,rfl⟩ := halvingPath_vals (-x) j _ h
      rw [mul_neg,← neg_mul]
      exact hFresh _ (Finset.mem_union_right _ (Finset.mem_image_of_mem _ (Finset.mem_range.mpr (by omega))))
  · rw [halvingPath_colours,halvingPath_colours,neg_neg]
    exact List.perm_append_comm

end HarmoniousTrees.Compact
