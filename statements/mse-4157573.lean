import Mathlib

/-!
# A congruence for the difference in Euler's form

Source: https://math.stackexchange.com/questions/4157573
Formalization: AI-generated with Codex (model gpt-6.2), submitted by @Genbox.

For odd m and p congruent to 1 modulo 4, the difference in the question
is a multiple of 4. In particular it cannot be 6.
-/

namespace OMA.S_mse_4157573

theorem main : ∀ (m p : ℤ) (k : ℕ) (hm : m % 2 = 1) (hp : p % 4 = 1),
    (m^2 - p^k) % 4 = 0 ∧ m^2 - p^k ≠ 6 := by
  sorry

end OMA.S_mse_4157573
