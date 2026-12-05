import Mathlib.Data.Nat.Prime.Basic
import Mathlib.Data.Finset.Card

/-!
# A397307: Number of primes of the form n - 2^k, where k >= 1.

Source: https://oeis.org/A397307
Credit: @stoyanov-x

The OEIS title counts prime values `n - 2^k` with `k >= 1`.  The entry also gives
the equivalent count of representations `n = p + 2^k`, with `p` prime and
`k > 0`.  We state that equivalence explicitly; in particular, the `k = 0`
convention of A109925 is not included.
-/

namespace OMA.S_oeis_a397307

/-- Exponents `k >= 1` for which `n - 2^k` is prime. -/
def exponents (n : ℕ) : Finset ℕ :=
  (Finset.range (n + 1)).filter fun k => 1 ≤ k ∧ (n - 2 ^ k).Prime

/-- The sequence value `a(n)`. -/
def a (n : ℕ) : ℕ :=
  (exponents n).card

/-- Prime representations `n = p + 2^k` with `k >= 1`. -/
noncomputable def primeRepresentations (n : ℕ) : Finset ℕ := by
  classical
  exact (Finset.range (n + 1)).filter fun p =>
    p.Prime ∧ ∃ k ∈ Finset.range (n + 1), 1 ≤ k ∧ p + 2 ^ k = n

/-- A397307: the required `k >= 1` prime count equals the number of disjoint
prime-plus-power-of-two representations. -/
theorem main : ∀ n : ℕ, 1 ≤ n →
    a n = (primeRepresentations n).card := by
  sorry

end OMA.S_oeis_a397307

