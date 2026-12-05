import Mathlib

namespace OMA.S_mo_225096

open MeasureTheory

/-- MathOverflow 225096, "On the Bhattacharyya distance"
https://mathoverflow.net/questions/225096

Let `X`, `Y` be continuous random variables supported on `ℝ⁺` with densities `f`, `g`. If the
Bhattacharyya distance `D_B(f,g) = -log ∫ √(f g)` is less than `ε`, is there any bound on
`∫₀^∞ log(1+x) (f(x) - g(x)) dx`? We state the existence of such a bound: for every `ε > 0` there
is `C` with `|∫₀^∞ log(1+x)(f - g)| ≤ C` for all such densities with `D_B(f,g) < ε` (for which the
integral exists). -/
theorem main : ∀ ε : ℝ, 0 < ε → ∃ C : ℝ, ∀ f g : ℝ → ℝ,
    (Measurable f ∧ (∀ x, 0 ≤ f x) ∧ (∀ x, x < 0 → f x = 0) ∧ Integrable f ∧ ∫ x, f x = 1) →
    (Measurable g ∧ (∀ x, 0 ≤ g x) ∧ (∀ x, x < 0 → g x = 0) ∧ Integrable g ∧ ∫ x, g x = 1) →
    IntegrableOn (fun x => Real.log (1 + x) * (f x - g x)) (Set.Ioi 0) →
    -Real.log (∫ x, Real.sqrt (f x * g x)) < ε →
    |∫ x in Set.Ioi 0, Real.log (1 + x) * (f x - g x)| ≤ C := by
  sorry

end OMA.S_mo_225096
