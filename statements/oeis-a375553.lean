import Mathlib

/-!
# OEIS A375553: smallest prime q with the concatenation (p + q)q prime

Source: https://oeis.org/A375553
Credit: Sudharsan Rajendiran

A375553(n), `n ≥ 1`, is the smallest prime `q` such that the decimal concatenation of `p + q` and
`q` is a prime number, where `p = prime(n)`. The entry conjectures that the image of the sequence
together with `{2, 5}` is the set of all primes. Since `2` and `5` can never occur (the
concatenation would end in the digit 2 or 5), the content of the conjecture is that every prime
`q ∉ {2, 5}` occurs as a term; this is what we state.

Conventions: `prime(n) = Nat.nth Nat.Prime (n - 1)`; the concatenation of `x` and `q` is
`x * 10 ^ (number of decimal digits of q) + q`, with the digit count `(Nat.digits 10 q).length`.
`a n` is defined with `sInf`; it equals a given prime `q` only if `q` is a genuine least witness.
-/

namespace OMA.S_oeis_a375553

/-- Decimal concatenation of `x` and `q` (for `q > 0`). -/
def concat (x q : ℕ) : ℕ := x * 10 ^ (Nat.digits 10 q).length + q

/-- A375553(n): the smallest prime `q` with `concat (prime(n) + q) q` prime. -/
noncomputable def a (n : ℕ) : ℕ :=
  sInf {q : ℕ | q.Prime ∧ (concat (Nat.nth Nat.Prime (n - 1) + q) q).Prime}

/-- Conjecture: every prime other than `2` and `5` is a term, i.e. `{2, 5}` together with the
image of `a` is the set of primes. -/
theorem main : ∀ q : ℕ, q.Prime → q ≠ 2 → q ≠ 5 → ∃ n : ℕ, 1 ≤ n ∧ a n = q := by
  sorry

end OMA.S_oeis_a375553
