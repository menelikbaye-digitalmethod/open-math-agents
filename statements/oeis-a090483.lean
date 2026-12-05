import Mathlib

/-!
# OEIS A090483: indices of zero in A090482

Source: https://oeis.org/A090483
Credit: Sudharsan Rajendiran

A090482(n) is the smallest prime `p` such that `tau(p-1) + tau(p+1) = n`, or 0 if no such number
exists, where `tau` is the number of divisors. A090483 lists the indices of zero in A090482:
`1, 2, 4, 6, 9, 15, 19`. David Wasserman conjectured (Nov 17 2005) that there are no more terms
(checked up to 200). We state that the set of `n` for which no prime `p` satisfies
`tau(p-1) + tau(p+1) = n` is exactly `{1, 2, 4, 6, 9, 15, 19}`.

Conventions: `tau m = m.divisors.card`; A090482(n) = 0 iff there is no prime `p` with
`tau(p-1) + tau(p+1) = n`, so the indices of zero form the set below (the index range of A090482
starts at `n = 1`, and `n = 0` is excluded explicitly).
-/

namespace OMA.S_oeis_a090483

/-- The number of divisors of `m`. -/
def tau (m : ℕ) : ℕ := m.divisors.card

/-- Wasserman's conjecture: A090482(n) = 0 exactly for `n ∈ {1, 2, 4, 6, 9, 15, 19}`. -/
theorem main :
    {n : ℕ | 1 ≤ n ∧ ¬ ∃ p : ℕ, p.Prime ∧ tau (p - 1) + tau (p + 1) = n} =
      ({1, 2, 4, 6, 9, 15, 19} : Set ℕ) := by
  sorry

end OMA.S_oeis_a090483
