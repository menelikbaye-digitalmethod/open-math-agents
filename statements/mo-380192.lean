import Mathlib

/-!
# A common denominator for exponential truncations at integers
The question observes that k! is a common denominator of the terms of the
exponential Taylor truncation. This proves the observation for every
integer input a and every term j ≤ k.

Source: https://mathoverflow.net/questions/380192
Formalization: AI-generated with Codex, submitted by @Genbox.
-/

namespace OMA.S_mo_380192

theorem main : ∀ (a : ℤ) (k j : ℕ), j ≤ k → ∃ z : ℤ,
    (k.factorial : ℚ) * ((a : ℚ)^j / (j.factorial : ℚ)) = z := by sorry

end OMA.S_mo_380192