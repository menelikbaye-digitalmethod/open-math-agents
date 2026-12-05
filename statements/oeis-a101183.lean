import Mathlib

/-!
# OEIS A101183: no term is zero

Source: https://oeis.org/A101183
Credit: @max-otc

Let f(m) = m + (sum of decimal digits of m). A101183(n) is the least k > 0 such that n divides f^k(n), or 0 if no such k exists.
The conjecture is that no term is zero, i.e. for every n ≥ 1 there is some k ≥ 1 with n ∣ f^[k] n.
Conventions: offset 1, n ≥ 1, k ≥ 1 (f is applied at least once).
-/

namespace OMA.S_oeis_a101183

/-- f(m) = m plus the sum of its decimal digits. -/
def f (m : ℕ) : ℕ := m + (Nat.digits 10 m).sum

/-- Conjecture: for every n ≥ 1, some positive number of applications of f to n gives a multiple of n. -/
theorem main : ∀ n : ℕ, 0 < n → ∃ k : ℕ, 0 < k ∧ n ∣ f^[k] n := by
  sorry

end OMA.S_oeis_a101183
