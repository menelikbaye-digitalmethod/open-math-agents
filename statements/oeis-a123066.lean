import Mathlib

/-!
# A123066: (Number of numbers <= n with an odd number of distinct prime factors) - (number of numbers <= n with an even number of distinct prime factors).

Source: https://oeis.org/A123066
Credit: @jsnider3

Formalizes the conjecture recorded in A123066 (analog of A072203 for the number of distinct
factors): the sequence changes sign infinitely often. (The entry also records, by Harvey P. Dale,
that the signs first change at n = 52 and then change again at n = 7954.)

Conventions:
* The number of distinct prime factors of k is `k.primeFactors.card` (omega(k), A001221).
* The data (offset 1: 0, 1, 2, 3, 4, 3, 4, 5, ...) count the numbers 2, ..., n: a(1) = 0 and
  a(2) = 1. The number 1, with zero distinct prime factors, is not counted (counting it as even
  would give a(1) = -1). `a n` is therefore the sum over 2 <= k <= n of +1 if omega(k) is odd and
  -1 if omega(k) is even, an integer.
* `changes sign infinitely often` is stated as: the sequence takes negative values for arbitrarily
  large n and positive values for arbitrarily large n.
-/

namespace OMA.S_oeis_a123066

/-- a(n) = #{2 <= k <= n : omega(k) odd} - #{2 <= k <= n : omega(k) even}. -/
def a (n : ℕ) : ℤ :=
  ∑ k ∈ Finset.Icc 2 n, (if Odd k.primeFactors.card then 1 else -1)

/-- The conjecture recorded in A123066: the sequence changes sign infinitely often. -/
theorem main : (∀ N : ℕ, ∃ n ≥ N, a n < 0) ∧ (∀ N : ℕ, ∃ n ≥ N, 0 < a n) := by
  sorry

end OMA.S_oeis_a123066
