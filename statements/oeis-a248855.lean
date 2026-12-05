import Mathlib

namespace OMA.S_oeis_a248855

/-- The smaller primes from the source's pairs at difference `2*d`. -/
def pairStarts (d : ℕ) : Set ℕ :=
  {p | p.Prime ∧ (p + 2*d).Prime}

/-- The `k`-th smaller prime, using the source's one-based indexing. -/
noncomputable def pairPrime (d k : ℕ) : ℕ :=
  Nat.nth (fun p : ℕ => p ∈ pairStarts d) (k - 1)

/-- Existence of the threshold in A248855 for each `d`.
Infinitude ensures the indexed primes exist. For positive `k`, taking
the `k*(k+1)`-th power converts the root comparison to integer powers.
Source: https://oeis.org/A248855 -/
theorem main :
    ∀ d : ℕ, (pairStarts d).Infinite ∧
      ∃ m : ℕ, 0 < m ∧ ∀ k : ℕ, m ≤ k →
        pairPrime d (k + 1) ^ k ≤ pairPrime d k ^ (k + 1) := by
  sorry

end OMA.S_oeis_a248855
