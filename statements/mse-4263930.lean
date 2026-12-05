import Mathlib

/-!
# A bound in the two intermediate cases

Source: https://math.stackexchange.com/questions/4263930
Formalization: AI-generated with Codex (model gpt-6.2), submitted by @Genbox.

When m lies strictly between 2^r and t, the gap in the proposed strict
bound is at least m plus the smaller of 2^r and t.
-/

namespace OMA.S_mse_4263930

theorem main : ∀ (m t : ℤ) (r : ℕ) (ht : 0 < t) (hm : min ((2 : ℤ)^r) t < m ∧ m < max ((2 : ℤ)^r) t),
    m^2 - 2^r*t ≤ m*|2^r-t| - (m + min (2^r) t) := by
  sorry

end OMA.S_mse_4263930
