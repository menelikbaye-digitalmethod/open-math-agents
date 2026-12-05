import Mathlib

/-!
# OEIS A263399: equal ratios (k + prime(m+1)^2)/(k + prime(m)^2)

Source: https://oeis.org/A263399
Credit: Sudharsan Rajendiran

A263399(n) counts pairs `(k, m)` with `0 < m < n` and `|k| < prime(m)^2` such that
`(k + prime(m+1)^2)/(k + prime(m)^2) = (k + prime(n+1)^2)/(k + prime(n)^2)`. Zhi-Wei Sun
conjectures: if `k, m, n` are integers with `0 < m < n` and `-2 prime(m) < k ≤ 2 prime(m)` and the
two ratios are equal, then `k = -9`, `m = 5` and `n = 11` (verified by Sun for n up to 2000).

Conventions: `pr m = prime(m)` is `Nat.nth Nat.Prime (m - 1)` (1-indexed). The ratios are compared in
`ℚ`; in the stated range of `k` both denominators are positive, since `prime(m)^2 - 2 prime(m) ≥ 0`
and `prime(n) > prime(m)`.
-/

namespace OMA.S_oeis_a263399

/-- `prime(m)`, the m-th prime (1-indexed), as an integer. -/
noncomputable def pr (m : ℕ) : ℤ := (Nat.nth Nat.Prime (m - 1) : ℤ)

theorem main : ∀ k : ℤ, ∀ m n : ℕ, 0 < m → m < n → -2 * pr m < k → k ≤ 2 * pr m →
    ((k + pr (m + 1) ^ 2 : ℤ) : ℚ) / ((k + pr m ^ 2 : ℤ) : ℚ) =
      ((k + pr (n + 1) ^ 2 : ℤ) : ℚ) / ((k + pr n ^ 2 : ℤ) : ℚ) →
    k = -9 ∧ m = 5 ∧ n = 11 := by
  sorry

end OMA.S_oeis_a263399
