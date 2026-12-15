module

public import HarmoniousTrees.Compact.RoundPieces
public import HarmoniousTrees.Compact.ClosingSites

@[expose] public section

/-! A prepared piece fixes its graph vertices and affine rows before
the numerical coordinates of a closing round are chosen. -/

namespace HarmoniousTrees.Compact

open TwoRootedChains

variable {V : Type*} [DecidableEq V] {parent : V → V} {root : V}

def preparedValues (g : ClosingGroup) (negative : List ℤ) (w x : ℤ) : List ℤ :=
  g.rows.map (evalRaw w x) ++ negative.map (fun o => o-x)

def auxiliaryClosingBound (oldRows reservedRows : ℕ) (K w x : ℤ) : ℤ :=
  5*((20*(10+oldRows+24+reservedRows)+1 : ℕ) : ℤ)+6*(2*K+|x|+|w|)

structure PreparedClosing (base : PartialRows parent root) where
  group : ClosingGroup
  negative : List ℤ
  negative_nodup : negative.Nodup
  keys : Finset V
  restore : Finset V
  install : ∀ (w x K : ℤ) (reserved : Finset ℤ) (P : PartialRows parent root),
    RoundPiece.Keeps base P →
    (∀ a ∈ base.rows.map Prod.snd, |a| ≤ K) →
    (∀ v ∈ keys, v ∉ P.used) → restore ⊆ P.temporary →
    (preparedValues group negative w x).Nodup →
    (∀ a ∈ preparedValues group negative w x, a ∉ P.rows.map Prod.snd) →
    ∃ Q : P.Patch, (Q.newRows.map Prod.fst).toFinset = keys ∧ Q.restore = restore ∧
      Q.newTemporary = ∅ ∧ Q.Transfer [w] [evalRaw w x group.terminal] ∧
      ∀ a ∈ Q.newRows.map Prod.snd, a ∈ preparedValues group negative w x ∨
        (a ∉ reserved ∧ |a| ≤ auxiliaryClosingBound (P.rows.map Prod.snd).toFinset.card
          reserved.card K w x)

namespace PreparedClosing

variable {base : PartialRows parent root} (P : PreparedClosing base)

def roundPiece (w x : ℤ) : RoundPiece V :=
  ⟨P.keys,P.restore,(preparedValues P.group P.negative w x).toFinset,
    [w],[evalRaw w x P.group.terminal]⟩

theorem roundPiece_installable (w x K C : ℤ) (ambient : Finset V) (reserved : Finset ℤ)
    (start : PartialRows parent root) (hStart : RoundPiece.Keeps base start)
    (hBase : ∀ a ∈ base.rows.map Prod.snd, |a| ≤ K)
    (hN : (preparedValues P.group P.negative w x).Nodup)
    (hSites : ∀ a ∈ preparedValues P.group P.negative w x, |a| ≤ C)
    (hAux : auxiliaryClosingBound ambient.card reserved.card K w x ≤ C) :
    (P.roundPiece w x).Installable start ambient reserved (fun a => |a| ≤ C) := by
  intro old hKeep hAmbient hReady
  obtain ⟨Q,hKeys,hRestore,hTemp,hTransfer,hNew⟩ :=
    P.install w x K reserved old (RoundPiece.Keeps.trans hStart hKeep) hBase hReady.1 hReady.2.1 hN
      (fun a ha => hReady.2.2 a (List.mem_toFinset.mpr ha))
  refine ⟨Q,⟨hKeys,hRestore,hTemp,hTransfer,?_,?_⟩⟩
  · intro z hz
    exact (hNew z hz).imp List.mem_toFinset.mpr And.left
  · intro z hz
    rcases hNew z hz with ha|⟨_,ha⟩
    · exact hSites z ha
    · have hCard : (old.rows.map Prod.snd).toFinset.card ≤ ambient.card := by
        have hh : (old.rows.map Prod.fst).toFinset ⊆ ambient :=
          fun _ h => hAmbient _ (List.mem_toFinset.mp h)
        rw [List.toFinset_card_of_nodup old.values_nodup,List.length_map]
        simpa only [List.toFinset_card_of_nodup old.keys_nodup,List.length_map] using Finset.card_le_card hh
      apply ha.trans (?_ : auxiliaryClosingBound _ _ _ _ _ ≤ _)
      apply le_trans _ hAux
      simp only [auxiliaryClosingBound,Nat.cast_add,Nat.cast_mul,Nat.cast_ofNat,Nat.cast_one]
      have hh : ((old.rows.map Prod.snd).toFinset.card : ℤ) ≤ ambient.card := by
        exact_mod_cast hCard
      linarith

end PreparedClosing

end HarmoniousTrees.Compact
