module

public import HarmoniousTrees.Compact.TemporaryRows
public import HarmoniousTrees.Compact.SideActivation
public import HarmoniousTrees.Compact.SideEndpoints

@[expose] public section

/-! Give a prepared side triple six temporary endpoint rows with the
joint labels required by its later graph closing. -/

namespace HarmoniousTrees.Compact.SidePaths.Place

variable {V : Type*} [DecidableEq V] {parent : V → V} {root : V} {c : ℕ}
  (P : Place parent c)

def endpointsKeys : List V := List.ofFn P.upper ++ List.ofFn P.lower

theorem assign_endpoints (old : PartialRows parent root) (hc : 0 < c) (reserve : Finset ℤ)
    (hKeys : P.endpointsKeys.Nodup) (hFresh : ∀ v ∈ P.endpointsKeys, v ∉ old.used) :
    ∃ a b : ℤ, ∃ Q : old.Patch, Q.newRows.map Prod.fst = P.endpointsKeys ∧
      Q.newTemporary = P.endpointsKeys.toFinset ∧ Q.restore = ∅ ∧ Q.Transfer [] [] ∧
      (∀ i, Q.apply.value (P.upper i) = p a b i ∧ p a b i ≠ 0) ∧
      (∀ i, Q.apply.value (P.lower i) = q c a b i ∧ q c a b i ≠ 0) ∧
      (∀ i j, 0 < j → j ≤ c → y c a b 0 (i+1) j ≠ y c a b 0 i j) ∧
      ∀ z ∈ Q.newRows.map Prod.snd, z ∉ reserve ∧
        |z| ≤ ((6+2*c : ℕ) : ℤ) * ((37+6*((old.rows.map Prod.snd).toFinset ∪ reserve).card+3*c : ℕ) : ℤ) := by
  let S := (old.rows.map Prod.snd).toFinset ∪ reserve
  obtain ⟨a,b,ha,haB,hb,hbB,hValN,hValFresh,hOffset⟩ := exists_side_endpoints hc S
  let rows := List.ofFn (fun i => (P.upper i,p a b i)) ++ List.ofFn (fun i => (P.lower i,q c a b i))
  have hK : rows.map Prod.fst = P.endpointsKeys := by simp [rows,endpointsKeys]
  have hV : rows.map Prod.snd = List.ofFn (endpoints c a b) := by
    apply List.ext_getElem
    · simp [rows]
    · intro i hi hj
      have hI : i < 6 := by simpa using hj
      interval_cases i <;> norm_num [rows,endpoints,List.getElem_append,List.length_ofFn]
  have hN : (rows.map Prod.snd).Nodup := hV.symm ▸ List.nodup_ofFn_ofInjective hValN
  have hFl (z : ℤ) (hz : z ∈ rows.map Prod.snd) : z ∉ S := by
    rw [hV] at hz
    obtain ⟨i,rfl⟩ := List.mem_ofFn.mp hz
    exact hValFresh i
  obtain ⟨Q,hRows,hQRest,hQTemp,hQTransfer⟩ := old.exists_temporary_rows rows (hK.symm ▸ hKeys) hN
    (fun v hv => hFresh v (hK ▸ hv))
    (fun z hz ho => hFl z hz (Finset.mem_union_left _ (List.mem_toFinset.mpr ho)))
  have hZ : 0 ∈ S := Finset.mem_union_left _ (List.mem_toFinset.mpr
    (by simpa only [old.root_value] using old.value_mem_rows old.root_used))
  have hBound (i : Fin 6) :
      |endpoints c a b i| ≤ ((6+2*c : ℕ) : ℤ) * ((37+6*S.card+3*c : ℕ) : ℤ) := by
    have ha' : |a| ≤ ((37+6*S.card+3*c : ℕ) : ℤ) := by simpa [abs_of_pos ha] using haB
    have hb' : |b| ≤ ((37+6*S.card+3*c : ℕ) : ℤ) := by simpa [abs_of_pos hb] using hbB
    have addBound : |a+b| ≤ 2*((37+6*S.card+3*c : ℕ) : ℤ) := by
      linarith [abs_add_le a b]
    fin_cases i
    · change |p a b 0| ≤ _
      rw [show p a b 0 = -2*a+b by simp [p,r]; ring]
      have hh := abs_add_le (-2*a) b
      rw [abs_mul,show |(-2:ℤ)| = 2 by decide] at hh
      push_cast at *
      nlinarith [show 0 ≤ (c:ℤ) by positivity,show (0:ℤ) ≤ (37+6*S.card+3*c : ℕ) by positivity]
    · change |p a b 1| ≤ _
      rw [show p a b 1 = -a-3*b by simp [p,r]; ring]
      rw [show -a-3*b = (-a)+(-3)*b by ring]
      have hh := abs_add_le (-a) ((-3)*b)
      rw [abs_neg,abs_mul,show |(-3:ℤ)| = 3 by decide] at hh
      push_cast at *
      nlinarith [show 0 ≤ (c:ℤ) by positivity,show (0:ℤ) ≤ (37+6*S.card+3*c : ℕ) by positivity]
    · change |p a b 2| ≤ _
      rw [show p a b 2 = 3*a+2*b by simp [p,r]; ring]
      have hh := abs_add_le (3*a) (2*b)
      rw [abs_mul,abs_mul,show |(3:ℤ)| = 3 by decide,show |(2:ℤ)| = 2 by decide] at hh
      push_cast at *
      nlinarith [show 0 ≤ (c:ℤ) by positivity,show (0:ℤ) ≤ (37+6*S.card+3*c : ℕ) by positivity]
    · change |(c:ℤ)*a| ≤ _
      rw [abs_mul,abs_of_nonneg (by positivity : 0 ≤ (c:ℤ))]
      exact (mul_le_mul_of_nonneg_left ha' (by positivity)).trans
        (mul_le_mul_of_nonneg_right (by push_cast; omega) (by positivity))
    · change |(c:ℤ)*b| ≤ _
      rw [abs_mul,abs_of_nonneg (by positivity : 0 ≤ (c:ℤ))]
      exact (mul_le_mul_of_nonneg_left hb' (by positivity)).trans
        (mul_le_mul_of_nonneg_right (by push_cast; omega) (by positivity))
    · change |(c:ℤ)*(-a-b)| ≤ _
      rw [show -a-b = -(a+b) by ring,abs_mul,abs_neg,abs_of_nonneg (by positivity : 0 ≤ (c:ℤ))]
      have hh := mul_le_mul_of_nonneg_left addBound (show 0 ≤ (c:ℤ) by positivity)
      push_cast at *
      nlinarith
  refine ⟨a,b,Q,(congrArg (List.map Prod.fst) hRows).trans hK,?_,hQRest,hQTransfer,?_,?_,hOffset,?_⟩
  · rwa [hK] at hQTemp
  · intro i
    have hh : (P.upper i,p a b i) ∈ rows := List.mem_append_left _ (List.mem_ofFn.mpr ⟨i,rfl⟩)
    exact ⟨Q.value_added _ _ (hRows.symm ▸ hh), fun hz => hFl _ (List.mem_map_of_mem hh) (hz.symm ▸ hZ)⟩
  · intro i
    have hh : (P.lower i,q c a b i) ∈ rows := List.mem_append_right _ (List.mem_ofFn.mpr ⟨i,rfl⟩)
    exact ⟨Q.value_added _ _ (hRows.symm ▸ hh), fun hz => hFl _ (List.mem_map_of_mem hh) (hz.symm ▸ hZ)⟩
  · intro z hz
    have hr : z ∈ rows.map Prod.snd := hRows ▸ hz
    refine ⟨fun he => hFl z hr (Finset.mem_union_right _ he),?_⟩
    rw [hV] at hr
    obtain ⟨i,rfl⟩ := List.mem_ofFn.mp hr
    exact hBound i

end HarmoniousTrees.Compact.SidePaths.Place
