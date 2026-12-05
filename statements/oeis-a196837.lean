import Mathlib

/-!
# OEIS A196837: Triangle of numerator polynomial coefficients for harmonic-number-type sums

Source: https://oeis.org/A196837
Credit: Wolfdieter Lang (2011)

The n-th row of triangle A196837 consists of the coefficients of the numerator polynomial
`P_n(x) = sum_{j=1}^n prod_{k != j, 1 <= k <= n} (1 - k * x)` of
`sum_{k=1}^n 1 / (1 - k * x) = P_n(x) / prod_{k=1}^n (1 - k * x)`.
Wolfdieter Lang (2011) states that for `n >= 1` and `0 <= m < n`,
`T(n, m) = (n - m) * S1(n + 1, n + 1 - m)`, where `S1` denotes the signed Stirling
numbers of the first kind (`[x^k] prod_{j=0}^{n-1} (x - j)`).
-/

namespace OMA.S_oeis_a196837

open Polynomial

/-- Numerator polynomial `P_n(x) = ∑_{j=1}^n ∏_{k ≠ j} (1 - k x)`. -/
noncomputable def P (n : ℕ) : ℤ[X] :=
  ∑ j ∈ Finset.Icc 1 n, ∏ k ∈ (Finset.Icc 1 n).erase j, (1 - (k : ℤ) • X)

/-- Coefficient `T(n, m) = [x^m] P_n(x)`. -/
noncomputable def T (n m : ℕ) : ℤ :=
  (P n).coeff m

/-- Signed Stirling numbers of the first kind `[x^k] ∏_{j=0}^{n-1} (x - j)`. -/
noncomputable def s1 (n k : ℕ) : ℤ :=
  (∏ j ∈ Finset.range n, (X - C (j : ℤ))).coeff k

theorem main : ∀ n : ℕ, 1 ≤ n → ∀ m : ℕ, m < n →
    T n m = ((n : ℤ) - (m : ℤ)) * s1 (n + 1) (n + 1 - m) := by
  sorry

end OMA.S_oeis_a196837
