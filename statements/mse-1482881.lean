import Mathlib

/-!
# Limit superior, limit inferior and a series involving the sum of the non-divisors of n

Source: https://math.stackexchange.com/questions/1482881
Credit: @marcusbuffett

For n >= 1 let delta(n) be the sum of the integers k with 1 <= k <= n such that k does not
divide n, so that delta(n) = n(n+1)/2 - sigma(n). The asker believes that the lim sup of
delta(n) / (n log log n) is not finite, and asks for the best unconditional statements about
(a) the lim sup and the lim inf of delta(n) / (n log log n), and
(a') the series C = sum over n >= 5041 of 1 / (delta(n) + e^gamma n log log n), which they show
converges under the Riemann hypothesis (via Robin's inequality), gamma being Euler's constant.

This file states the unconditional answers to these two questions: delta(n) / (n log log n)
tends to +infinity (so its lim sup and its lim inf are both +infinity), and the series C
converges. The optional parts of the post (other normalisations n^alpha (log log n)^beta, a
numerical value of C, statements under the Riemann hypothesis) are not stated.
-/

open Filter

namespace OMA.S_mse_1482881

/-- `delta n` is the sum of the integers `k` with `1 ≤ k ≤ n` and `k ∤ n`. -/
def delta (n : ℕ) : ℕ := ∑ k ∈ (Finset.Icc 1 n).filter (fun k => ¬ k ∣ n), k

/-- `delta n / (n log log n) → +∞`, and the series
`∑_{n ≥ 5041} 1 / (delta n + e^γ n log log n)` converges. -/
theorem main :
    Tendsto (fun n : ℕ => (delta n : ℝ) / ((n : ℝ) * Real.log (Real.log (n : ℝ)))) atTop atTop ∧
    Summable (fun n : ℕ => 1 / ((delta (n + 5041) : ℝ) +
      Real.exp Real.eulerMascheroniConstant * ((n + 5041 : ℕ) : ℝ) *
        Real.log (Real.log ((n + 5041 : ℕ) : ℝ)))) := by
  sorry

end OMA.S_mse_1482881
