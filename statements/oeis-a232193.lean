import Mathlib.Combinatorics.Enumerative.Stirling
import Mathlib.GroupTheory.Perm.Cycle.Type
import Mathlib.Data.Rat.Cast.Order
import Mathlib.Data.Nat.Prime.Basic

/-!
# OEIS A232193: the expected length of a uniformly chosen cycle

First choose a uniform permutation of n points and then a uniform cycle of
that permutation. Average the cycle lengths, including fixed points, in both
stages. Michel Marcus conjectured the reduced numerator is the numerator of
the inclusive sum of A002657(k)/A091137(k) for 0 ≤ k ≤ n.

A002657(k) is the numerator of the signless Cauchy number of the second kind:
integrating the rising factorial on [0,1] gives the unsigned Stirling sum
below. A091137 is the Hirzebruch product over primes up to k+1.

Sources: https://oeis.org/A232193, https://oeis.org/A002657, https://oeis.org/A091137
-/
namespace OMA.S_oeis_a232193
open Finset

/-- Each part of the permutation's partition is a cycle length, with multiplicity. -/
noncomputable def semanticMean (n : ℕ) : ℚ :=
  (∑ σ : Equiv.Perm (Fin n), (σ.partition.parts.sum : ℚ) / σ.partition.parts.card) /
    Fintype.card (Equiv.Perm (Fin n))

def cauchy (n : ℕ) : ℚ := ∑ j ∈ range (n+1), (n.stirlingFirst j : ℚ) / (j+1)

def hirzebruch (n : ℕ) : ℕ :=
  ∏ p ∈ (range (n+2)).filter Nat.Prime, p^(n/(p-1))

def proposed (n : ℕ) : ℚ := ∑ k ∈ range (n+1), ((cauchy k).num : ℚ) / hirzebruch k

theorem main : ∀ n : ℕ, 1 ≤ n → (semanticMean n).num = (proposed n).num := by
  sorry

end OMA.S_oeis_a232193
