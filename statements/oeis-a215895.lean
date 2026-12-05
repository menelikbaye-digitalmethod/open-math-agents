import Mathlib

/-!
# OEIS A215895: primes centered in a 6-term symmetric arithmetic pattern of primes

Source: https://oeis.org/A215895
Credit: Sudharsan Rajendiran

A215895 lists the primes `p` for which there is a number `D` such that `p - 3D`, `p - 2D`, `p - D`,
`p + D`, `p + 2D`, `p + 3D` are all primes. The entry conjectures that only 130633 primes are not in the
sequence, namely 2, 3, ..., 94532497 (so 94532497 is the largest prime not in the sequence).

We state this as: the set of primes not in the sequence has exactly 130633 elements and its greatest
element is 94532497. (`IsGreatest` also gives that the set is bounded, hence finite, so `Set.ncard` is
the genuine number of elements.)

Conventions: `D` is a positive natural number (with `D = 0` every prime would qualify trivially).
Subtraction is in `ℕ`; when `3 * D ≥ p` the truncated value `p - 3 * D = 0` is not prime, so such `D`
never qualify, exactly as in the integer reading.
-/

namespace OMA.S_oeis_a215895

/-- The defining property of A215895: there is `D > 0` with `p - 3D, p - 2D, p - D, p + D, p + 2D, p + 3D`
all prime. -/
def HasPattern (p : ℕ) : Prop :=
  ∃ D : ℕ, 0 < D ∧ (p - 3 * D).Prime ∧ (p - 2 * D).Prime ∧ (p - D).Prime ∧
    (p + D).Prime ∧ (p + 2 * D).Prime ∧ (p + 3 * D).Prime

/-- The primes that are not terms of A215895. -/
def missing : Set ℕ := {p | p.Prime ∧ ¬ HasPattern p}

theorem main : Set.ncard missing = 130633 ∧ IsGreatest missing 94532497 := by
  sorry

end OMA.S_oeis_a215895
