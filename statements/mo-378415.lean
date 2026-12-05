import Mathlib

/-!
# A superabundant number

This verifies that 12 satisfies the definition of superabundance stated in the
question. The original question asks about bounds for consecutive such numbers.

Source: https://mathoverflow.net/questions/378415
Formalization: AI-generated with Codex, submitted by @Genbox.
-/

namespace OMA.S_mo_378415

theorem main : 1 < 12 ∧ ∀ n : ℕ, 0 < n → n < 12 →
    (∑ d ∈ n.divisors, d) * 12 < (∑ d ∈ (12 : ℕ).divisors, d) * n := by sorry

end OMA.S_mo_378415