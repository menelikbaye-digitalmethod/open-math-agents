import Mathlib.Data.Finset.Card

/-!
Manuel Lafond's question on extending partial dominating sets in smallest tournaments.
Source: https://mathoverflow.net/questions/177894
Credit: @psolowes

The universal version asks for one constant and applies to every smallest tournament.
The cutoff in the tournament order expresses the source's large-enough qualification.
The condition `c ≤ k` restricts the claim to meaningful cardinalities `k - c`.
-/

namespace OMA.S_mo_177894

def IsTournament {n : ℕ} (edge : Fin n → Fin n → Prop) : Prop :=
  (∀ v, ¬ edge v v) ∧ (∀ v w, v ≠ w → (edge v w ↔ ¬ edge w v))

def Dominates {n : ℕ} (edge : Fin n → Fin n → Prop) (U : Finset (Fin n)) : Prop :=
  ∀ v, v ∈ U ∨ ∃ u ∈ U, edge u v

def HasDominationNumber {n : ℕ} (edge : Fin n → Fin n → Prop) (k : ℕ) : Prop :=
  (∃ U : Finset (Fin n), U.card = k ∧ Dominates edge U) ∧
    ∀ U : Finset (Fin n), Dominates edge U → k ≤ U.card

def IsMinimumOrder {n : ℕ} (k : ℕ) : Prop :=
  ∀ (m : ℕ) (other : Fin m → Fin m → Prop),
    IsTournament other → HasDominationNumber other k → n ≤ m

theorem main :
    ∃ c N : ℕ, ∀ (k n : ℕ) (edge : Fin n → Fin n → Prop),
      c ≤ k → N ≤ n →
      IsTournament edge → HasDominationNumber edge k → IsMinimumOrder (n := n) k →
      ∀ U : Finset (Fin n), U.card = k - c →
        ∃ U' : Finset (Fin n), Disjoint U U' ∧ U'.card = c ∧ Dominates edge (U ∪ U') := by
  sorry

end OMA.S_mo_177894
