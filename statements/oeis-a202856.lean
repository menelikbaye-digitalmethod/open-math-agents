import Mathlib

/-!
# OEIS A202856, conjectured recurrence (R. J. Mathar, Dec 04 2013)

A202856: "Moments of the quadratic coefficient of the characteristic polynomial of a random
matrix in SU(2) X SU(2) (inside USp(4))."

The OEIS entry gives the formula
`a(n) = Sum_{k=0..n} binomial(n, k)*2^(n-k)*c(k)^2`, where `c() = A126120()`
(A126120 is the sequence of Catalan numbers interleaved with zeros: `c(2m) = Catalan(m)`,
`c(2m+1) = 0`), and the conjecture

  `(n+2)^2*a(n) + 2*(-3*n^2-5*n-1)*a(n-1) - 4*(n-1)*(n-5)*a(n-2) + 24*(n-1)*(n-2)*a(n-3) = 0`.

The sequence starts `1, 2, 5, 14, 44, 152, 569, 2270, ...` (offset 0). The recurrence is stated
for `n ≥ 3`, where all four indices are natural numbers.
-/

namespace OMA.S_oeis_a202856

/-- A126120: Catalan numbers interleaved with zeros. -/
def c (k : ℕ) : ℕ := if k % 2 = 0 then catalan (k / 2) else 0

/-- A202856 through the formula of the OEIS entry. -/
def a (n : ℕ) : ℕ := ∑ k ∈ Finset.range (n + 1), n.choose k * 2 ^ (n - k) * c k ^ 2

/-- Mathar's conjectured recurrence for A202856. -/
theorem main : ∀ n : ℕ, 3 ≤ n →
    ((n : ℤ) + 2) ^ 2 * (a n : ℤ) + 2 * (-3 * (n : ℤ) ^ 2 - 5 * (n : ℤ) - 1) * (a (n - 1) : ℤ)
      - 4 * ((n : ℤ) - 1) * ((n : ℤ) - 5) * (a (n - 2) : ℤ)
      + 24 * ((n : ℤ) - 1) * ((n : ℤ) - 2) * (a (n - 3) : ℤ) = 0 := by
  sorry

end OMA.S_oeis_a202856
