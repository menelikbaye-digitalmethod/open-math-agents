import Mathlib

/-!
# OEIS A397591: parity conjecture

Source: https://oeis.org/A397591
Credit: @max-otc

The g.f. A(x) = sum_{n>=1} a(n) x^n is the power series over ℤ with zero constant term such that
[x^(n-1)] (1 - A(x))^n / (1 - n*x) = 0 for all n > 1. Since 1/(1 - n x) = sum n^j x^j, this
coefficient is sum_{k<n} n^(n-1-k) * [x^k] (1 - A)^n. This determines A uniquely.
Conjecture: for n > 3, a(n) is odd iff n = 2^k - 1 or n = 2^k + 1 for some k > 1.
Here n = 2^k - 1 is written as n + 1 = 2^k to avoid truncated subtraction.
-/

namespace OMA.S_oeis_a397591

/-- The defining condition on a power series `A` over ℤ. -/
def IsA397591 (A : PowerSeries ℤ) : Prop :=
  PowerSeries.constantCoeff A = 0 ∧
  ∀ n : ℕ, 1 < n →
    ∑ k ∈ Finset.range n, (n : ℤ) ^ (n - 1 - k) * PowerSeries.coeff k ((1 - A) ^ n) = 0

theorem main : ∀ A : PowerSeries ℤ, IsA397591 A →
    ∀ n : ℕ, 3 < n →
      (Odd (PowerSeries.coeff n A) ↔
        ∃ k : ℕ, 1 < k ∧ (n + 1 = 2 ^ k ∨ n = 2 ^ k + 1)) := by
  sorry

end OMA.S_oeis_a397591
