import Mathlib

/-!
# OEIS A342965: a cyclic power sum of a permutation that is a square

Source: https://oeis.org/A342965 (OEIS Foundation, CC BY-SA 4.0).

Entry: Number of permutations tau of {1,...,n} with tau(n) = n such that
tau(1)^tau(2) + ... + tau(n-1)^tau(n) + tau(n)^tau(1) is a square (offset 2;
a(4) = 1 with 2^1 + 1^3 + 3^4 + 4^2 = 10^2).

Conjecture (Zhi-Wei Sun): a(n) > 0 for all n > 3.

Formalization notes:
* {1,...,n} is modelled by `Fin n`, the element i standing for i + 1, so a
  permutation τ of `Fin n` gives tau(i+1) = τ i + 1.
* tau(n) = n is the condition that τ fixes the last element (index n - 1).
* The cyclic sum pairs position i with `finRotate n i` (= i + 1 mod n), which
  includes the final term tau(n)^tau(1).
-/

namespace OMA.S_oeis_a342965

/-- For every n > 3 some permutation tau of {1,...,n} with tau(n) = n makes
tau(1)^tau(2) + ... + tau(n)^tau(1) a perfect square. -/
theorem main :
    ∀ n : ℕ, 3 < n →
      ∃ τ : Equiv.Perm (Fin n),
        (∀ i : Fin n, (i : ℕ) = n - 1 → (τ i : ℕ) = n - 1) ∧
        IsSquare (∑ i : Fin n, ((τ i : ℕ) + 1) ^ ((τ (finRotate n i) : ℕ) + 1)) := by
  sorry

end OMA.S_oeis_a342965
