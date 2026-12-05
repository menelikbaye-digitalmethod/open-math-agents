import Mathlib

/-!
# Coverage of the greedy sequence defined by prime-factor sums

Source: https://oeis.org/A354075. Start with 2 and 3. The next unused
integer has its sum of prime factors coprime to the previous sum and
not coprime to the sum two places back. Prime factors are counted
with multiplicity, as in A001414.
-/

namespace OMA.S_oeis_a354075

def factorSum (n : ℕ) : ℕ :=
  n.primeFactors.sum fun p => p * n.factorization p

def nextChoices (a : ℕ → ℕ) (i : ℕ) : Set ℕ :=
  {m | 2 ≤ m ∧ (∀ j ≤ i + 1, m ≠ a j) ∧
    Nat.Coprime (factorSum m) (factorSum (a (i + 1))) ∧
    ¬ Nat.Coprime (factorSum m) (factorSum (a i))}

theorem main :
    ∃ a : ℕ → ℕ, a 0 = 2 ∧ a 1 = 3 ∧
      (∀ i, IsLeast (nextChoices a i) (a (i + 2))) ∧
      ∀ m : ℕ, 2 ≤ m → ∃ i, a i = m := by
  sorry

end OMA.S_oeis_a354075
