import Mathlib

/-!
# A096659: Earliest C such that x^2 + (2n-1)x + C is prime for all 0 <= x <= n

Source: https://oeis.org/A096659

Under Dickson's conjecture, for every `n >= 1` there exists `C : ℕ` such that
`x^2 + (2*n - 1)*x + C` is prime for all `0 <= x <= n`.
-/

namespace OMA.S_oeis_a096659

theorem main :
    ∀ n : ℕ, 1 ≤ n → ∃ C : ℕ, ∀ x ≤ n, (x ^ 2 + (2 * n - 1) * x + C).Prime := by
  sorry

end OMA.S_oeis_a096659
