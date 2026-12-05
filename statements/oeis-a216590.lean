import Mathlib

/-!
# OEIS A216590: primes p with p - k*d prime for k = 1..7 for some d > 0

Source: https://oeis.org/A216590
Credit: Sudharsan Rajendiran

A216590 lists the primes `p` for which there is a number `d > 0` such that the seven numbers
`p - k*d`, `k = 1, ..., 7`, are all primes. The entry conjectures that only 5254157 primes are not in
the sequence, the largest of them being 5082095279. We state: the set of primes not in the sequence
has exactly 5254157 elements, and 5082095279 is its greatest element. (The entry also records a
general conjecture about k-term progressions for every k, which is not specific to this sequence and
is not stated here.)

Conventions: subtraction is in `ℕ`; if `k*d ≥ p` the truncated value `p - k*d = 0` is not prime, so this
agrees with requiring the seven numbers to be positive primes.
-/

namespace OMA.S_oeis_a216590

/-- The terms of A216590: primes `p` with some `d > 0` such that `p - k*d` is prime for `k = 1..7`. -/
def S : Set ℕ :=
  {p | p.Prime ∧ ∃ d : ℕ, 0 < d ∧ ∀ k ∈ Finset.Icc 1 7, (p - k * d).Prime}

/-- The primes that are not terms of A216590. -/
def missing : Set ℕ := {p | p.Prime ∧ p ∉ S}

theorem main : missing.ncard = 5254157 ∧ IsGreatest missing 5082095279 := by
  sorry

end OMA.S_oeis_a216590
