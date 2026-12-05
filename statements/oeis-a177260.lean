import Mathlib

/-!
# OEIS A177260, conjectured recurrence (R. J. Mathar, Jul 26 2022)

A177260: "Number of derangements of {1,2,...,n} having no adjacent 4-cycles (an adjacent 4-cycle
is a cycle of the form (i,i+1,i+2,i+3))."

The OEIS entry gives the explicit formula

  `a(n) = Sum_{s=0..n} Sum_{t=0..floor((n-s)/4)} (-1)^(s+t)*(n-3*t)!/(s!*t!)`

and the conjecture

  `a(n) = (n-1)*a(n-1) + (n-1)*a(n-2) + 2*a(n-4) + (n-1)*a(n-5) + 3*a(n-8)`.

The sequence starts `1, 0, 1, 2, 8, 44, 262, 1846, 14789, ...` (offset 0). In the formula the
quotient `(n-3*t)!/(s!*t!)` is an integer because `s + 4*t ≤ n`. The recurrence is stated for
`n ≥ 8`, where all indices are natural numbers.
-/

namespace OMA.S_oeis_a177260

/-- A177260 through the explicit formula of the OEIS entry. -/
def a (n : ℕ) : ℤ :=
  ∑ s ∈ Finset.range (n + 1), ∑ t ∈ Finset.range ((n - s) / 4 + 1),
    (-1) ^ (s + t) * (((n - 3 * t).factorial / (s.factorial * t.factorial) : ℕ) : ℤ)

/-- Mathar's conjectured recurrence for A177260. -/
theorem main : ∀ n : ℕ, 8 ≤ n →
    a n = ((n : ℤ) - 1) * a (n - 1) + ((n : ℤ) - 1) * a (n - 2) + 2 * a (n - 4)
      + ((n : ℤ) - 1) * a (n - 5) + 3 * a (n - 8) := by
  sorry

end OMA.S_oeis_a177260
