module

public import HarmoniousTrees.Compact.SideEndpoints
public import HarmoniousTrees.Compact.ClosingResidues

@[expose] public section

/-! The side-path vertices supply positive-slope parents for the attached
forest and three negative-slope internal rows. -/

namespace HarmoniousTrees.Compact.SidePaths

open HarmoniousTrees.TwoRootedChains

def seed (c : ℕ) (a b : ℤ) (i : Fin 3) (j : Fin c) : RawRow :=
  ⟨(0,j.val+1),y c a b 0 i (j.val+1)⟩

def negativeOffsets (a b : ℤ) : List ℤ := List.ofFn (u a b 0)

theorem seed_evaluation (c : ℕ) (a b x w : ℤ) (i : Fin 3) (j : Fin c) :
    evalRaw w x (seed c a b i j) = y c a b x i (j.val+1) := by
  rw [y_affine c a b x i]
  simp [evalRaw,seed]

theorem seed_slope_positive (c : ℕ) (a b : ℤ) (i : Fin 3) (j : Fin c) :
    (seed c a b i j).coeff.1 = 0 ∧ 0 < (seed c a b i j).coeff.2 := by
  simp [seed]

private theorem cyclic_neighbours {i j : Fin 3} (h : i ≠ j) : i+1 = j ∨ j+1 = i := by
  fin_cases i <;> fin_cases j <;> simp_all

theorem seed_injective {c : ℕ} {a b : ℤ}
    (hOffsets : ∀ i j, 0 < j → j ≤ c → y c a b 0 (i+1) j ≠ y c a b 0 i j) :
    Function.Injective (fun s : Fin 3 × Fin c => seed c a b s.1 s.2) := by
  rintro ⟨i,j⟩ ⟨k,l⟩ he
  have hJ := congrArg (fun r : RawRow => r.coeff.2) he
  have hJL : j = l := by
    apply Fin.ext
    change j.val+1 = l.val+1 at hJ
    omega
  subst l
  have hY := congrArg RawRow.offset he
  change y c a b 0 i (j.val+1) = y c a b 0 k (j.val+1) at hY
  by_cases h : i = k
  · subst k
    rfl
  · have hj : j.val+1 ≤ c := Nat.succ_le_of_lt j.isLt
    rcases cyclic_neighbours h with he|he
    · exact (hOffsets i _ (by omega) hj (he.symm ▸ hY.symm)).elim
    · exact (hOffsets k _ (by omega) hj (he.symm ▸ hY)).elim

theorem u_injective {a b x : ℤ} (hp : ∀ i, p a b i ≠ 0) :
    Function.Injective (u a b x) := by
  intro i j he
  by_contra h
  rcases cyclic_neighbours h with hn|hn
  · have hU : u a b x i+p a b i = u a b x j := (u_advance a b x i).trans (congrArg _ hn)
    exact hp i (by omega)
  · have hU : u a b x j+p a b j = u a b x i := (u_advance a b x j).trans (congrArg _ hn)
    exact hp j (by omega)

theorem negativeOffsets_nodup {a b : ℤ} (hp : ∀ i, p a b i ≠ 0) :
    (negativeOffsets a b).Nodup :=
  List.nodup_ofFn_ofInjective (u_injective hp)

theorem negative_evaluation_mem (a b x : ℤ) (i : Fin 3) :
    u a b x i ∈ (negativeOffsets a b).map (fun o => o-x) := by
  apply List.mem_map.mpr
  refine ⟨u a b 0 i,List.mem_ofFn.mpr ⟨i,rfl⟩,?_⟩
  rw [u_affine a b x i,u_affine a b 0 i]
  omega

theorem negative_evaluation (a b x : ℤ) (i : Fin 3) :
    (negativeOffsets a b).get (Fin.cast (by simp [negativeOffsets]) i)-x =
      u a b x i := by
  simp only [u_affine a b x i,negativeOffsets,List.get_ofFn]
  rw [sub_eq_add_neg,add_comm]
  congr 2

end HarmoniousTrees.Compact.SidePaths
