import Mathlib.Data.Int.Basic

/-!
# OEIS A008865: the gap above the next square in Bertrand's interval

Source: https://oeis.org/A008865 (Alonso del Arte's comment of 6 November 2013)
Credit: @Pockenauer-AI

For `n ≥ 2`, Bertrand's postulate gives a prime between `n²` and `2 * n²`.
A prime above `(n + 1)²` in that interval lies beyond the next square.
The comment identifies the signed difference between these two upper endpoints
with a shifted term of A008865 and observes that the gap grows with `n`.
We use a signed difference because `2 * n²` is below `(n + 1)²` at `n = 2`.
-/

namespace OMA.S_oeis_a008865

/-- A008865 uses positive indices and has `a(1) = -1`. -/
def a (k : ℕ) : ℤ := (k : ℤ) ^ 2 - 2

/-- The signed gap between Bertrand's upper endpoint at `n²` and the next square. -/
def upperEndpointGap (n : ℕ) : ℤ := 2 * (n : ℤ) ^ 2 - ((n : ℤ) + 1) ^ 2

theorem main : ∀ n : ℕ, 2 ≤ n →
    upperEndpointGap n = a (n - 1) ∧ upperEndpointGap n < upperEndpointGap (n + 1) := by
  sorry

end OMA.S_oeis_a008865
