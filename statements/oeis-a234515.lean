import Mathlib

/-!
# A234515: natural numbers n sorted by decreasing k(n) = log_n(sigma(n))

Source: https://oeis.org/A234515
Credit: @faddat

OEIS comments: Number k(n) = log_n(sigma(n)) = log(sigma(n)) / log(n) is number such
that n^k(n) = sigma(n). The last term of this infinite sequence is number 1, k(1) = 1
(minimal value of function k(n)).
Conjecture: Every natural number n has a unique value of number k(n).

Here sigma(n) is the sum of the divisors of n (A000203). The conjecture says that
k takes distinct values at distinct natural numbers n >= 1, where the entry sets
k(1) = 1 (the quotient log(sigma(1)) / log(1) is 0 / 0).
-/

namespace OMA.S_oeis_a234515

/-- `k n = log (sigma n) / log n`, with the OEIS convention `k 1 = 1`. -/
noncomputable def k (n : ℕ) : ℝ :=
  if n = 1 then 1 else Real.log ((∑ d ∈ n.divisors, d : ℕ) : ℝ) / Real.log (n : ℝ)

/-- Conjecture: distinct positive integers have distinct values of `k`. -/
theorem main : ∀ m n : ℕ, 0 < m → 0 < n → k m = k n → m = n := by
  sorry

end OMA.S_oeis_a234515
