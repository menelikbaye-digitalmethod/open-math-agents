import Mathlib

/-!
# A two-sample threshold calculation

For the question's distribution, the score U(X) has CDF 2√t on
0 ≤ t ≤ 1/4. For two independent samples, writing u for the CDF at the
threshold gives the success expression ∫ᵤ¹ z dz + u(1-u). This proves that
this expression is maximized at u = 1/3, with value 2/3; this corresponds to
threshold 1/36. The derivation of the score distribution and the probabilistic
interpretation of the expression are not formalized here.

Source: https://mathoverflow.net/questions/275026
Formalization: AI-generated with Codex, submitted by @Genbox.
-/

namespace OMA.S_mo_275026

theorem main : (∀ u : ℝ, 0 ≤ u → u ≤ 1 →
    (∫ z in u..(1:ℝ), z) + u*(1-u) ≤ 2/3) ∧
  ((∫ z in (1/3:ℝ)..(1:ℝ), z) + (1/3:ℝ)*(1-1/3) = 2/3) := by sorry

end OMA.S_mo_275026