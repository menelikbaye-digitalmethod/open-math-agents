import Mathlib

/-!
# A344695: a(n) = gcd(sigma(n), psi(n)), where sigma is the sum of divisors function, A000203, and
psi is the Dedekind psi function, A001615.

Source: https://oeis.org/A344695
Credit: @Squee451

Data (offset 1): 1, 3, 4, 1, 6, 12, 8, 3, 1, 18, 12, 4, 14, 24, 24, 1, 18, 3, 20, 6, 32, 36, 24, ...

Conjecture (in the entry's comments; the entry is by Antti Karttunen and Peter Munn, May 26 2021):
the set of primes that appear in the sequence is A065091 (the odd primes).
(The comment continues with examples: 5 first appears at a(366025) = 5, where 366025 = 5^2 * 11^4,
and 17 appears at the latest by a(17^2 * 103^16) = 17.)

Conventions.
* `sigma n` is the sum of the divisors of `n`.
* `psi n` is the Dedekind psi function `n * ∏_{p | n} (1 + 1/p)`, written as the sum of `n / d`
  over the squarefree divisors `d` of `n` (each division is exact); e.g. `psi 12 = 12 + 6 + 4 + 2`.
* The statement: a prime `p` equals `a n` for some `n ≥ 1` if and only if `p` is odd (`p ≠ 2`).
-/

namespace OMA.S_oeis_a344695

/-- The sum of the divisors of `n`. -/
def sigma (n : ℕ) : ℕ := ∑ d ∈ n.divisors, d

/-- The Dedekind psi function. -/
def psi (n : ℕ) : ℕ := ∑ d ∈ n.divisors.filter Squarefree, n / d

/-- `a(n) = gcd(sigma(n), psi(n))`. -/
def a (n : ℕ) : ℕ := Nat.gcd (sigma n) (psi n)

theorem main : ∀ p : ℕ, p.Prime → ((∃ n : ℕ, 1 ≤ n ∧ a n = p) ↔ p ≠ 2) := by
  sorry

end OMA.S_oeis_a344695
