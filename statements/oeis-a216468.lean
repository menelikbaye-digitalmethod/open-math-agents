import Mathlib

/-!
# OEIS A216468: primes p with p - k*d prime for k = 1..6 for some d > 0

Source: https://oeis.org/A216468
Credit: Sudharsan Rajendiran

A216468 lists the primes `p` for which there is a number `d > 0` such that the six numbers
`p - k*d`, `k = 1, ..., 6`, are all primes. The entry conjectures that only 312722 primes are not in
the sequence, the largest of them being 198702899. We state: the set of primes not in the sequence
has exactly 312722 elements, and 198702899 is its greatest element.

Conventions: subtraction is in `ℕ`; if `k*d ≥ p` the truncated value `p - k*d = 0` is not prime, so this
agrees with requiring the six numbers to be positive primes.
-/

namespace OMA.S_oeis_a216468

/-- The terms of A216468: primes `p` with some `d > 0` such that `p - k*d` is prime for `k = 1..6`. -/
def S : Set ℕ :=
  {p | p.Prime ∧ ∃ d : ℕ, 0 < d ∧ ∀ k ∈ Finset.Icc 1 6, (p - k * d).Prime}

/-- The primes that are not terms of A216468. -/
def missing : Set ℕ := {p | p.Prime ∧ p ∉ S}

theorem main : missing.ncard = 312722 ∧ IsGreatest missing 198702899 := by
  sorry

end OMA.S_oeis_a216468
