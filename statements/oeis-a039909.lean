import Mathlib

/-!
# A039909: Largest coefficient of a product of alternating geometric sums

Source: https://oeis.org/A039909
-- Credit: @julianibarz

Statement:
Conjecture: a(n) ~ 6 * n^n / exp(n).

Conventions:
- The OEIS offset is 0; the empty product at n = 0 is 1, so a(0) = 1.
- The product is over i = 1, ..., n, with factor sum_{j=0}^i (-q)^j.
- Coefficients are integers, defined by coefficient convolution when each new
  factor is multiplied in. The maximum is over degrees 0 through n(n+1)/2,
  the degree of this product. Largest means signed value, not absolute value.
- The asymptotic equivalence is for real sequences as n tends to infinity
  through natural numbers, with n^n computed in the reals and exp the real
  exponential. It means the ratio tends to 1, not equality at finite n.
- The saved OEIS entry was used because the live page and b-file returned 403.
-/

namespace OMA.S_oeis_a039909

/-- Coefficient of q^k in the product of the factors indexed by 1 through n.
The successor step multiplies by the factor sum_{j=0}^{n+1} (-q)^j. -/
def coefficient : ℕ → ℕ → ℤ
  | 0, k => if k = 0 then 1 else 0
  | n + 1, k =>
      ∑ j ∈ Finset.range (n + 2),
        if j ≤ k then (-1 : ℤ) ^ j * coefficient n (k - j) else 0

/-- The largest signed coefficient, including degrees zero through n(n+1)/2. -/
def a (n : ℕ) : ℤ :=
  (Finset.range (n * (n + 1) / 2 + 1)).sup' (by simp) (coefficient n)

theorem main :
    Asymptotics.IsEquivalent Filter.atTop (fun n : ℕ => (a n : ℝ))
      (fun n : ℕ => 6 * (n : ℝ) ^ n / Real.exp (n : ℝ)) := by
  sorry

end OMA.S_oeis_a039909
