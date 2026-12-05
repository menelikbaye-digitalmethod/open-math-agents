import Mathlib

/-!
# A234519: natural numbers n sorted by decreasing k(n) = sigma(n)^(1/n)

Source: https://oeis.org/A234519
Credit: @faddat

OEIS comments: Number k(n) = sigma(n)^(1/n) is number such that k(n)^n = sigma(n).
The last term of this infinite sequence is number 1, k(1) = 1 (minimal value of
function k(n)).
Conjecture: Every natural number n has a unique value of number k(n).

Here sigma(n) is the sum of the divisors of n (A000203). The conjecture says that
k takes distinct values at distinct natural numbers n >= 1.
-/

namespace OMA.S_oeis_a234519

/-- `k n = sigma(n) ^ (1 / n)`, the positive real with `k n ^ n = sigma n`. -/
noncomputable def k (n : ℕ) : ℝ :=
  ((∑ d ∈ n.divisors, d : ℕ) : ℝ) ^ ((1 : ℝ) / (n : ℝ))

/-- Conjecture: distinct positive integers have distinct values of `k`. -/
theorem main : ∀ m n : ℕ, 0 < m → 0 < n → k m = k n → m = n := by
  sorry

end OMA.S_oeis_a234519
