import Mathlib

/-!
# OEIS A329181: iterated concatenation of the two middle divisors until a prime is reached

Source: https://oeis.org/A329181
Credit: Sudharsan Rajendiran

A329181: a(n) = n if n is 1 or prime; otherwise let m be the concatenation of the two divisors
in the middle of the list of divisors of n (that is, `d` and `n/d` where `d` is the largest divisor
of `n` with `d ≤ sqrt n`; for a square `n` both are `sqrt n`); if m is prime then a(n) = m,
otherwise repeat with n = m. N. J. A. Sloane remarks (Feb 23 2020) that it is only a conjecture that
this process always terminates. We state that conjecture: for every `n ≥ 2`, some iterate of the
concatenation map at `n` is prime.

Conventions: the concatenation of `d` and `e` (in this order, as decimal strings) is
`d * 10^(number of decimal digits of e) + e`.
-/

namespace OMA.S_oeis_a329181

/-- The largest divisor `d` of `n` with `d * d ≤ n`. -/
def midDiv (n : ℕ) : ℕ := ((Nat.divisors n).filter fun d => d * d ≤ n).sup id

/-- The concatenation (in decimal) of the two middle divisors `d` and `n / d` of `n`. -/
def step (n : ℕ) : ℕ :=
  midDiv n * 10 ^ (Nat.digits 10 (n / midDiv n)).length + n / midDiv n

theorem main : ∀ n : ℕ, 2 ≤ n → ∃ k : ℕ, (step^[k] n).Prime := by
  sorry

end OMA.S_oeis_a329181
