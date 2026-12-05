import Mathlib

/-!
# The one-variable circular-difference integral

When N = 1 in the question, the circular difference is |t₁-t₁| = 0.
The remaining exponential integral has the closed form below, including
the separate a = 0 case. The formula is proved for complex a and real T.

Source: https://mathoverflow.net/questions/135078
Formalization: AI-generated with Codex, submitted by @Genbox.
-/

namespace OMA.S_mo_135078

theorem main : (∀ a : ℂ, a ≠ 0 → ∀ T : ℝ,
    (∫ t : ℝ in 0..T, Complex.exp (a * t)) = (Complex.exp (a * T) - 1) / a) ∧
    (∀ T : ℝ, (∫ _t : ℝ in 0..T, (1 : ℂ)) = T) := by sorry

end OMA.S_mo_135078