import Mathlib

/-!
# A156170: asymptotic growth of coefficients of a formal exponential

Source: https://oeis.org/A156170
-- Credit: @julianibarz

Statement:
Conjecture: log(a(n)) ~ n^2 * log(2)/4.

Conventions:
- OEIS offset 0: a(0) = 1.
- The ordinary generating function is exp(sum over m >= 1 of
  (sum over k >= 1 of k^m * x^k)^m / m), interpreted formally over the rationals.
- powerCoeff computes coefficients of a power by Cauchy convolution; innerCoeff
  is the coefficient of x^k in the inner series. logCoeff and a expand the
  displayed sum and formal exponential coefficientwise. Since the inner series
  and its displayed sum have constant coefficient zero, only m <= n and j <= n
  contribute to the coefficient of x^n. No convergence of real series is assumed.
- The integer coefficients are represented in the rationals without rounding.
- log is the natural logarithm; asymptotic equivalence means the ratio tends
  to 1 as the natural-number index tends to infinity.
-/

namespace OMA.S_oeis_a156170

open scoped BigOperators Topology

def powerCoeff (f : ℕ → ℚ) : ℕ → ℕ → ℚ
  | 0, n => if n = 0 then 1 else 0
  | j + 1, n => ∑ k ∈ Finset.range (n + 1), f k * powerCoeff f j (n - k)

def innerCoeff (m k : ℕ) : ℚ := if k = 0 then 0 else (k : ℚ) ^ m

def logCoeff (n : ℕ) : ℚ :=
  ∑ m ∈ Finset.Icc 1 n, powerCoeff (innerCoeff m) m n / (m : ℚ)

def a (n : ℕ) : ℚ :=
  ∑ j ∈ Finset.range (n + 1), powerCoeff logCoeff j n / (j.factorial : ℚ)

theorem main :
    Filter.Tendsto
      (fun n : ℕ => Real.log (a n : ℝ) / ((n : ℝ) ^ 2 * Real.log 2 / 4))
      Filter.atTop (𝓝 1) := by
  sorry

end OMA.S_oeis_a156170
