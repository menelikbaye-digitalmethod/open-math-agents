import Mathlib

/-!
# OEIS A153635: primes of the form 4*x^3 + 27*y^2

Source: https://oeis.org/A153635
Credit: @trnorga

A153635 lists the primes of the form `4*x^3 + 27*y^2` with `x` positive or negative, i.e. with `x`
ranging over the integers; `y` ranges over the integers as well. The entry records the open
conjecture (Granville, quoted in COMMENTS: `The most desired open problem in [asymptotic sieves]
is to show that 4a^3 + 27b^2 is prime for infinitely many pairs of integers a, b`; see also
Hardy and Wright, An Introduction to the Theory of Numbers, 6th ed., p. 595) that infinitely many
primes arise this way. That infinitude is the claim stated here; the entry notes it would give
infinitely many cubic polynomials with prime discriminant and infinitely many non-isomorphic
elliptic curves over the rationals with prime conductor.

Conventions: `p` ranges over the natural numbers and is prime; `x` and `y` range over `ℤ`, so
negative `x` is allowed, as in the entry's own example `1427 = 4*(-694)^3 + 27*7037^2`.
-/

namespace OMA.S_oeis_a153635

/-- `p` is a prime of the form `4*x^3 + 27*y^2` with `x` and `y` integers. -/
def InSeq (p : ℕ) : Prop :=
  p.Prime ∧ ∃ x y : ℤ, 4 * x ^ 3 + 27 * y ^ 2 = (p : ℤ)

/-- The conjecture recorded in A153635: infinitely many primes of the form `4*x^3 + 27*y^2`. -/
theorem main : {p : ℕ | InSeq p}.Infinite := by
  sorry

end OMA.S_oeis_a153635
