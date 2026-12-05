import Mathlib

/-!
# Zeros of the partial sums sum_{k=0}^n (-1)^k/(z-k)

Source: https://mathoverflow.net/questions/504205
Credit: @zarnab222-dev

The question writes D_n(z) = sum_{k=0}^n (-1)^k/(z-k) = P_n(z)/Q_n(z) with Q_n(z) = prod_{k=0}^n (z-k), and states
that, by a sign argument on the real axis, one can check that P_n has no real zeros.
This states that claim for every n. Clearing denominators, the numerator is
P_n(z) = sum_{k=0}^n (-1)^k prod_{j in {0..n}, j != k} (z - j), and the statement says P_n(x) is nonzero for every
real x.
-/

namespace OMA.S_mo_504205

/-- The numerator `P_n` of `D_n = P_n / Q_n`. -/
def P (n : ℕ) (x : ℝ) : ℝ :=
  ∑ k ∈ Finset.range (n + 1), (-1) ^ k * ∏ j ∈ (Finset.range (n + 1)).erase k, (x - j)

theorem main : ∀ n : ℕ, ∀ x : ℝ, P n x ≠ 0 := by
  sorry

end OMA.S_mo_504205
