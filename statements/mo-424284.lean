import Mathlib

/-!
# A two-term average over the field with three elements

For the k = 1, p = 3, a₁ = 1 case of the finite-field average in the
question, we show that its unnormalized sum equals the square of the sum of f.
Consequently the normalized average is exactly the square of the mean.

Source: https://mathoverflow.net/questions/424284
Formalization: AI-generated with Codex (model gpt-6.1-terra), submitted by @Genbox.
-/

namespace OMA.S_mo_424284

theorem main : ∀ f : ZMod 3 → ℝ,
    (∑ m : ZMod 3, ∑ n : ZMod 3, f m * f (m+n)) =
      (∑ m : ZMod 3, f m)^2 := by sorry

end OMA.S_mo_424284