import Mathlib

/-!
# A306225: Number of ways to write n as w + x^5 + pen(y) + pen(z), where w is 0 or 1, and x,y,z are integers with x >= w and pen(y) < pen(z), and where pen(m) denotes the pentagonal number m*(3*m-1)/2.

Source: https://oeis.org/A306225
Credit: @JeremyDevs

Formalizes the conjecture recorded in OEIS A306225 (Zhi-Wei Sun, Jan 30 2019): Conjecture: a(n) >
0 for all n > 0. In other words, any positive integer can be written as the sum of two fifth
powers of nonnegative integers one of which is 0 or 1, and two distinct generalized pentagonal
numbers.

Conventions:
* The sequence has offset 1 (data 1, 2, 3, 2, 2, 2, 4, 4, 4, 2, 1, 2, ...).
* a(n) > 0 says that a representation as in the OEIS name exists: w is 0 or 1, x is an integer
  with x >= w (so x is a natural number), y and z are integers with pen(y) < pen(z), where pen(m)
  = m*(3m-1)/2 (helper `pen`, an exact division in `ℤ`).
-/

namespace OMA.S_oeis_a306225

/-- pen(m) = m*(3m-1)/2 for an integer m. -/
def pen (m : ℤ) : ℤ := m * (3 * m - 1) / 2

/-- The conjecture recorded in A306225. -/
theorem main : ∀ n : ℕ, 0 < n → ∃ (w x : ℕ) (y z : ℤ), (w = 0 ∨ w = 1) ∧ w ≤ x ∧ pen y < pen z ∧
    (n : ℤ) = w + x ^ 5 + pen y + pen z := by
  sorry

end OMA.S_oeis_a306225
