import Mathlib

/-!
# OEIS A133158, conjectured recurrence (R. J. Mathar, Jun 30 2013)

A133158: "Binomial transform of A126568, second binomial transform of A026641."
(A126568 is itself the binomial transform of A026641.) The sequence starts
`1, 3, 12, 57, 294, 1578, 8658, 48177, ...` (offset 0).

A026641 starts `1, 1, 4, 13, 46, 166, 610, ...` and its OEIS entry gives the formula
`a(n) = (-1)^n*Sum_{k=0..n} (-1)^k*C(n+k, k)`, used here as its definition. The binomial transform
of a sequence `f` is `n ↦ Sum_{k=0..n} C(n,k)*f(k)`.

Conjecture in the entry of A133158:

  `2*n*a(n) + (-19*n+12)*a(n-1) + 6*(8*n-11)*a(n-2) + 36*(-n+2)*a(n-3) = 0`.

It is stated for `n ≥ 3`, where all indices are natural numbers.
-/

namespace OMA.S_oeis_a133158

/-- A026641: `(-1)^n * Sum_{k=0..n} (-1)^k * C(n+k, k)`. -/
def b (n : ℕ) : ℤ := (-1) ^ n * ∑ k ∈ Finset.range (n + 1), (-1) ^ k * ((n + k).choose k : ℤ)

/-- The binomial transform of a sequence. -/
def binomialTransform (f : ℕ → ℤ) (n : ℕ) : ℤ :=
  ∑ k ∈ Finset.range (n + 1), (n.choose k : ℤ) * f k

/-- A133158: the second binomial transform of A026641. -/
def a (n : ℕ) : ℤ := binomialTransform (binomialTransform b) n

/-- Mathar's conjectured recurrence for A133158. -/
theorem main : ∀ n : ℕ, 3 ≤ n →
    2 * (n : ℤ) * a n + (-19 * (n : ℤ) + 12) * a (n - 1) + 6 * (8 * (n : ℤ) - 11) * a (n - 2)
      + 36 * (-(n : ℤ) + 2) * a (n - 3) = 0 := by
  sorry

end OMA.S_oeis_a133158
