import Mathlib

/-!
# Longest weakly increasing subsequences of squares modulo a prime

Source: https://mathoverflow.net/questions/290565
Credit: @Brean0

The question compares the longest increasing subsequence of a polynomial
progression with the random-permutation asymptotic (2 + o(1)) √p. This
statement treats the square map and uses the author's nonstrict convention
for the residues. The order of indices and the order of residues are those
of their integer representatives from 0 through p − 1. The source also
asks about inversion and other polynomial or rational maps.
-/

namespace OMA.S_mo_290565

/-- Largest number of indices that can be read in increasing order while
their least nonnegative square residues are weakly increasing. -/
noncomputable def squareLIS (p : ℕ) : ℕ := by
  classical
  exact ((Finset.range p).powerset.filter fun s =>
    ∀ x ∈ s, ∀ y ∈ s, x < y → x ^ 2 % p ≤ y ^ 2 % p).sup Finset.card

/-- Does the normalized length converge to two as p tends to infinity
through the primes? -/
theorem main : ∀ ε : ℝ, 0 < ε → ∃ N : ℕ, ∀ p : ℕ, p.Prime → N ≤ p →
    |(squareLIS p : ℝ) / Real.sqrt p - 2| < ε := by
  sorry

end OMA.S_mo_290565
