import Mathlib

namespace OMA.S_oeis_a238373

/-- The old zero-based position of the card in new position i. The
one-based odd cards go first in increasing order, then the even cards
in decreasing order. -/
def shuffle (n : ℕ) (i : ℤ) : ℤ :=
  min (2 * i) (2 * (n : ℤ) - 1 - 2 * i)

/-- The least positive number of shuffles restoring all n positions. -/
noncomputable def shuffleOrder (n : ℕ) : ℕ :=
  sInf {k | 0 < k ∧ ∀ i : ℤ, 0 ≤ i → i < n → (shuffle n)^[k] i = i}

/-- A003558(k) is the least positive exponent giving either sign of 1. -/
noncomputable def suborder (k : ℕ) : ℕ :=
  sInf {r | 0 < r ∧
    (((2 : ℤ)^r ≡ 1 [ZMOD 2 * (k : ℤ) + 1]) ∨
      ((2 : ℤ)^r ≡ -1 [ZMOD 2 * (k : ℤ) + 1]))}

/-- The modified inward shuffle has the order of the corresponding
term of A003558. The argument 2*n-1 matches the deck of n cards. -/
theorem main : ∀ n : ℕ, 3 ≤ n → shuffleOrder n = suborder (n - 1) := by
  sorry

end OMA.S_oeis_a238373
