import Mathlib

/-!
Source: https://mathoverflow.net/questions/378906

The asker looks for real functions f and g on [0, 1] satisfying the two integral equations,
the first for every x in [0, 1] and the second for every y in [0, 1], under the conditions
stated in the question: f and g non-decreasing, f(0) = 0, g(0) = 1, f with values in the
non-negative reals and g positive (g takes values in the non-negative reals and never vanishes).
The question is read as the existence of such a pair. Under these conditions all integrands are
bounded and measurable on [0, 1], so the Lean convention for non-integrable functions plays no role.
-/

namespace OMA.S_mo_378906

theorem main : ∃ f g : ℝ → ℝ,
    MonotoneOn f (Set.Icc 0 1) ∧ MonotoneOn g (Set.Icc 0 1) ∧
    f 0 = 0 ∧ g 0 = 1 ∧
    (∀ x ∈ Set.Icc (0 : ℝ) 1, 0 ≤ f x) ∧ (∀ y ∈ Set.Icc (0 : ℝ) 1, 0 < g y) ∧
    (∀ x ∈ Set.Icc (0 : ℝ) 1,
      ∫ y in (0 : ℝ)..1, 1 / g y * Real.exp (f x / g y) * (x + f x / g y - f x) = 0) ∧
    (∀ y ∈ Set.Icc (0 : ℝ) 1,
      ∫ x in (0 : ℝ)..1, f x / g y ^ 2 * Real.exp (f x / g y) * (y + f x / g y - f x) = 0) := by
  sorry

end OMA.S_mo_378906
