import Mathlib

/-!
# A203775: a Gamma-function formula for sqrt(v(2n+1)/(2 v(2n))), v = A203773

Source: https://oeis.org/A203775
Credit: @ivillar

Status: open conjecture (Velin Yanev, Nov 14 2016).

A203773 (offset 1): Vandermonde sequence using x^2 + y^2 applied to (0,1,1,2,2,...,floor(n/2)),
that is v(n) = Product_{1 <= i < j <= n} (c(i)^2 + c(j)^2) with c(i) = floor(i/2);
data 1, 1, 2, 200, 160000, 24336000000, ...

A203775 (offset 1): square root of v(2n+1)/(2 v(2n)), where v = A203773;
data 1, 20, 1170, 136000, 26276900, ...

Conjecture (Velin Yanev, Nov 14 2016): a(n) = n*gamma((1-i)*n)*gamma((1+i)*n)*sinh(n*Pi)/Pi.

Formalization: `v` is A203773 as above, a(n) is the real square root of the real number
v(2n+1)/(2 v(2n)), and the identity is stated in the complex numbers with Mathlib's complex
Gamma function `Complex.Gamma`, for every n >= 1.
-/

namespace OMA.S_oeis_a203775

/-- A203773(n) = Product_{1 <= i < j <= n} (floor(i/2)^2 + floor(j/2)^2). -/
def v (m : ℕ) : ℕ := ∏ j ∈ Finset.Icc 1 m, ∏ i ∈ Finset.Ico 1 j, ((i / 2) ^ 2 + (j / 2) ^ 2)

/-- A203775(n) = sqrt(v(2n+1)/(2 v(2n))). -/
noncomputable def a (n : ℕ) : ℝ := Real.sqrt ((v (2 * n + 1) : ℝ) / (2 * (v (2 * n) : ℝ)))

/-- Yanev's conjecture: a(n) = n Gamma((1-i)n) Gamma((1+i)n) sinh(n Pi) / Pi for n >= 1. -/
theorem main : ∀ n : ℕ, 1 ≤ n →
    ((a n : ℝ) : ℂ) = (n : ℂ) * Complex.Gamma ((1 - Complex.I) * n) *
      Complex.Gamma ((1 + Complex.I) * n) * Complex.sinh (n * Real.pi) / Real.pi := by
  sorry

end OMA.S_oeis_a203775
