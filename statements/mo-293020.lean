import Mathlib

/-!
# Simulate coin tossing by die tossing

Source: https://mathoverflow.net/questions/293020

Compares the sum of `n` i.i.d. fair coin tosses in `{-1, +1}` (`coinPMF n`) with the sum of
`m` i.i.d. fair `2k`-sided die tosses in `{-(2k-1), -(2k-3), ..., -1, +1, ..., 2k-1}`
(`diePMF m k`) under total variation distance `tvDist`:

1. **Parity obstruction:** Whenever `n % 2 ≠ m % 2`, the supports are disjoint and
   `tvDist (coinPMF n) (diePMF m k) = 1`.
2. **Exact variances:** `Var(coin_n) = n` and `Var(die_{m,k}) = m (4k² - 1) / 3`.
3. **Uniform `O(1 / √m)` TV upper bound:** There exists a universal constant `C > 0` such that
   for all `m ≥ 1`, `k ≥ 1`, and `n : ℕ` with `n % 2 = m % 2` and
   `|n - m (4k² - 1) / 3| ≤ (4k² - 1) / 3`, we have
   `tvDist (coinPMF n) (diePMF m k) ≤ C / Real.sqrt m`.
-/

namespace OMA.S_mo_293020

/-- Probability mass function on `ℤ` of the sum of `n` i.i.d. fair coin tosses in `{-1, +1}`. -/
noncomputable def coinPMF : ℕ → ℤ → ℝ
  | 0, z => if z = 0 then 1 else 0
  | n + 1, z => (coinPMF n (z - 1) + coinPMF n (z + 1)) / 2

/-- Probability mass function on `ℤ` of the sum of `m` i.i.d. fair `2k`-sided die tosses in
`{-(2k - 1), -(2k - 3), ..., -1, +1, ..., 2k - 1}`. -/
noncomputable def diePMF : ℕ → ℕ → ℤ → ℝ
  | 0, _, z => if z = 0 then 1 else 0
  | m + 1, k, z =>
      (1 / (2 * (k : ℝ))) *
        ∑ j : Fin (2 * k), diePMF m k (z - (2 * (j : ℤ) + 1 - 2 * (k : ℤ)))

/-- Total variation distance between two probability distributions on `ℤ`. -/
noncomputable def tvDist (f g : ℤ → ℝ) : ℝ :=
  (1 / 2) * ∑' z : ℤ, |f z - g z|

theorem main :
    (∀ n m k : ℕ, 1 ≤ k → n % 2 ≠ m % 2 → tvDist (coinPMF n) (diePMF m k) = 1) ∧
    (∀ n : ℕ, ∑' z : ℤ, (z : ℝ) ^ 2 * coinPMF n z = (n : ℝ)) ∧
    (∀ m k : ℕ, 1 ≤ k →
      ∑' z : ℤ, (z : ℝ) ^ 2 * diePMF m k z = (m : ℝ) * (4 * (k : ℝ) ^ 2 - 1) / 3) ∧
    (∃ C : ℝ, 0 < C ∧ ∀ m k n : ℕ, 1 ≤ m → 1 ≤ k → n % 2 = m % 2 →
      |(n : ℝ) - (m : ℝ) * (4 * (k : ℝ) ^ 2 - 1) / 3| ≤ (4 * (k : ℝ) ^ 2 - 1) / 3 →
      tvDist (coinPMF n) (diePMF m k) ≤ C / Real.sqrt (m : ℝ)) := by
  sorry

end OMA.S_mo_293020
