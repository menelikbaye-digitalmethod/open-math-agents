import FormalConjectures.ErdosProblems.«1052»
import Mathlib

/-!
# Bounded prime support and finiteness

Takeshi Goto, Upper bounds for unitary perfect numbers and unitary harmonic numbers,
Rocky Mountain J. Math. 37 (2007), no. 5, 1557–1576. DOI 10.1216/rmjm/1194275935.
Goto's exponent uses the total prime count. With at most k odd prime factors,
there are at most k + 1 prime factors in total.
-/

namespace OMA.R_Erdos1052_erdos_1052_R48

/-- An explicit size bound in terms of the number of distinct odd prime factors. -/
def H1 : Prop :=
  ∀ k n : ℕ, Erdos1052.IsUnitaryPerfect n → (n.primeFactors.erase 2).card ≤ k →
    n < 2 ^ (2 ^ (k + 1))

/-- The number of distinct prime factors of a unitary perfect number is uniformly bounded. -/
def H2 : Prop :=
  ∃ k : ℕ, ∀ n : ℕ, Erdos1052.IsUnitaryPerfect n → n.primeFactors.card ≤ k

open Finset

theorem main : H1 → H2 → type_of% @Erdos1052.erdos_1052 := by
  intro hsize ⟨k, hcount⟩
  apply (finite_toSet (range (2 ^ (2 ^ (k + 1))))).subset
  intro n hn
  exact mem_range.mpr (hsize k n hn ((card_erase_le).trans (hcount n hn)))

end OMA.R_Erdos1052_erdos_1052_R48
