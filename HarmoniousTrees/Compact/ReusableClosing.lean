module

public import HarmoniousTrees.Compact.PreparedClosing
public import HarmoniousTrees.Compact.ClosingBounds
public import HarmoniousTrees.Compact.RowScaling

@[expose] public section

/-! Prepare a closing assignment at any common integer scale. The number
of vertices and the coefficients stay bounded independently of the tree. -/

namespace HarmoniousTrees.Compact

open RootedChains TwoRootedChains

variable {V : Type*} [DecidableEq V] {parent : V → V} {root : V}
  {base R : PartialRows parent root}

theorem RoundPiece.Keeps.value_subset (hKeep : RoundPiece.Keeps base R) :
    ∀ a ∈ base.rows.map Prod.snd, a ∈ R.rows.map Prod.snd := by
  intro a ha
  rw [← map_rowLabel base.keys_nodup] at ha
  obtain ⟨v,hv,rfl⟩ := List.mem_map.mp ha
  change base.value v ∈ R.rows.map Prod.snd
  rw [← (hKeep v hv).2]
  exact R.value_mem_rows (hKeep v hv).1

def PreparedClosing.weaken (P : PreparedClosing base) (h : RoundPiece.Keeps base R) :
    PreparedClosing R where
  group := P.group
  negative := P.negative
  negative_nodup := P.negative_nodup
  keys := P.keys
  restore := P.restore
  install := fun w x K reserved old hKeep hB =>
    P.install w x K reserved old (h.trans hKeep) (fun a ha => hB a (h.value_subset a ha))

structure PreparedClosing.Small (P : PreparedClosing base) (K : ℕ) (c H : ℤ) : Prop where
  length : P.group.rows.length+P.negative.length ≤ K
  terminal : rowBound K ((K:ℤ)*H) P.group.terminal
  raw : ∀ r ∈ P.group.rows, rowBound K ((K:ℤ)*H) r
  offsets : ∀ o ∈ P.negative, |o| ≤ (K:ℤ)*H
  divisible : ∀ r ∈ P.group.seeds, c ∣ r.offset

theorem PreparedClosing.Small.mono {P : PreparedClosing base} {K N : ℕ} {c H : ℤ}
    (h : P.Small K c H) (hH : 0 ≤ H) (hk : K ≤ N) : P.Small N c H := by
  have hm := mul_le_mul_of_nonneg_right (show (K:ℤ) ≤ N by exact_mod_cast hk) hH
  exact ⟨h.length.trans hk,rowBound_mono hk hm h.terminal,
    fun r hr => rowBound_mono hk hm (h.raw r hr),fun o ho => (h.offsets o ho).trans hm,h.divisible⟩

def ReusableClosing (base : PartialRows parent root) (keys restore : Finset V) (K : ℕ) : Prop :=
  ∀ (c : ℤ) (hc : c ≠ 0) (H : ℤ), 0 ≤ H →
    (∀ a ∈ (base.scaleRows c hc).rows.map Prod.snd, |a| ≤ H) →
    ∃ P : PreparedClosing (base.scaleRows c hc), P.keys = keys ∧ P.restore = restore ∧ P.Small K c H

theorem ReusableClosing.realize {keys restore : Finset V} {K : ℕ}
    (h : ReusableClosing base keys restore K)
    (c : ℤ) (hc : c ≠ 0) (hKeep : RoundPiece.Keeps (base.scaleRows c hc) R)
    (H : ℤ) (hH : 0 ≤ H) (hB : ∀ a ∈ R.rows.map Prod.snd, |a| ≤ H) :
    ∃ P : PreparedClosing R, P.keys = keys ∧ P.restore = restore ∧ P.Small K c H := by
  obtain ⟨P,hKeys,hRest,hS⟩ := h c hc H hH (fun a ha => hB a (hKeep.value_subset a ha))
  exact ⟨P.weaken hKeep,hKeys,hRest,⟨hS.length,hS.terminal,hS.raw,hS.offsets,hS.divisible⟩⟩

theorem ReusableClosing.mono {keys restore : Finset V} {K N : ℕ}
    (h : ReusableClosing base keys restore K) (hk : K ≤ N) : ReusableClosing base keys restore N := by
  intro c hc H hH hB
  obtain ⟨P,hK,hR,hS⟩ := h c hc H hH hB
  exact ⟨P,hK,hR,hS.mono hH hk⟩

theorem PreparedClosing.small_of_seeds (P : PreparedClosing base) (L M : ℕ) (hM : 1 ≤ M)
    (c H : ℤ) (hH : 0 ≤ H)
    (hLen : P.group.seeds.length + P.group.shifts.length + P.negative.length ≤ L)
    (hSeed : ∀ r ∈ P.group.seeds, rowBound M ((M:ℤ)*H) r)
    (hNeg : ∀ o ∈ P.negative, |o| ≤ (M:ℤ)*H)
    (hDiv : ∀ r ∈ P.group.seeds, c ∣ r.offset) :
    P.Small (L+2^L*M) c H := by
  let N := L+2^L*M
  have hLen' : P.group.shifts.length ≤ L := by omega
  have hN : 2^P.group.shifts.length*M ≤ N :=
    (Nat.mul_le_mul_right M (Nat.pow_le_pow_right (by decide : 0 < 2) hLen')).trans (Nat.le_add_left _ _)
  have hMN : M ≤ N := le_trans (Nat.le_mul_of_pos_left _ (by positivity)) hN
  have hm := mul_le_mul_of_nonneg_right (show (M:ℤ) ≤ N by exact_mod_cast hMN) hH
  have hn : (2:ℤ)^P.group.shifts.length*((M:ℤ)*H) ≤ (N:ℤ)*H := by
    rw [← mul_assoc]
    exact mul_le_mul_of_nonneg_right (by exact_mod_cast hN) hH
  have hMH : 0 ≤ (M:ℤ)*H := by positivity
  refine ⟨?_,rowBound_mono hN hn (P.group.terminal_bound hM hMH hSeed),?_,
    fun o ho => (hNeg o ho).trans hm,hDiv⟩
  · simpa only [ClosingGroup.rows,ClosingGroup.chainLabels,List.length_append,chain_labels_length] using
      hLen.trans (Nat.le_add_right L (2^L*M))
  · intro r hr
    rcases List.mem_append.mp hr with hr|hr
    · exact rowBound_mono hMN hm (hSeed r hr)
    · apply rowBound_mono hN hn
      exact raw_labels_bound P.group.earlier
        (by simpa [rowBound,rawStart,start] using And.intro hM hMH) hSeed hr

end HarmoniousTrees.Compact
