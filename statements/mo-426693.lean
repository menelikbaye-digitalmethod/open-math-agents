import Mathlib

/-!
# The limit of a ratio of distinctness-weighted exponential series

Source: https://mathoverflow.net/questions/426693
Credit: @artnoage

For positive n the probability of j distinct draws is written as a product
of the factors (1 - i/n) clipped below at zero. This is the falling factorial
divided by n^j, including the zero value when j > n. The limit is indexed
by n + 1 so that the sample size is always positive.
-/

namespace OMA.S_mo_426693

open Filter
open scoped Topology

noncomputable def distinctProb (n j : ℕ) : ℝ :=
  ∏ i ∈ Finset.range j, max (1 - (i : ℝ) / n) 0

noncomputable def series (n a b : ℕ) : ℝ :=
  ∑' k : ℕ, (n : ℝ) ^ k / (k.factorial : ℝ) * distinctProb n (a * k + b)

theorem main :
    ∀ a b : ℕ, ∃ t : ℝ,
      0 < t ∧ t + (a : ℝ) * t ^ a = 1 ∧
        (∀ s : ℝ, 0 < s → s + (a : ℝ) * s ^ a = 1 → s = t) ∧
        Tendsto (fun n : ℕ => series (n + 1) a b / series (n + 1) a 0)
          atTop (𝓝 (t ^ b)) := by
  sorry

end OMA.S_mo_426693
