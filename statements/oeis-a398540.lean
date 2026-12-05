import Mathlib

/-!
# The consecutive win-probability ratio in the Number Challenge

Source: https://oeis.org/A398540.
For positive integer parameters k and n-k+1, the regularized incomplete
beta function is the binomial tail with parameters n and x. Use this
polynomial form in the recurrence. The listed decimal is a numerical
estimate of the conjectured limit.
-/

namespace OMA.S_oeis_a398540

open Filter

noncomputable def betaTail (n k : ℕ) (x : ℝ) : ℝ :=
  ∑ j ∈ Finset.Icc k n, (n.choose j : ℝ) * x ^ j * (1 - x) ^ (n - j)

def WinRecurrence (W : ℕ → ℝ) : Prop :=
  W 0 = 1 ∧ W 1 = 1 ∧ ∀ n : ℕ, 2 ≤ n →
    W n = (∑ k ∈ Finset.Icc 1 n, W (k - 1) * W (n - k) *
      (betaTail n k ((k : ℝ) / n) - betaTail n k (((k : ℝ) - 1) / n))) / n

theorem main :
    ∀ W : ℕ → ℝ, WinRecurrence W →
      ∃ r : ℝ, 0 < r ∧ r < 1 ∧ Tendsto (fun n : ℕ => W (n + 1) / W n) atTop (nhds r) := by
  sorry

end OMA.S_oeis_a398540
