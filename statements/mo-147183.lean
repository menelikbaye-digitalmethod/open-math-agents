import Mathlib
/-! # Quantifying the “flatness” of functions which are the Fourier transforms of positive functions
https://mathoverflow.net/questions/147183

Use uniform deviation from the central value on a prescribed window as the flatness statistic. Even fixing unit spectral mass, positivity alone forces no positive lower bound on it.
-/
namespace OMA.S_mo_147183
open MeasureTheory
noncomputable def ft (g : ℝ → ℝ) (t : ℝ) : ℂ := ∫ w : ℝ, (g w : ℂ) * Complex.exp (Complex.I * (w : ℂ) * t)
theorem main : ∀ R ε : ℝ, 0 < R → 0 < ε → ∃ g : ℝ → ℝ, Integrable g ∧ (∀ w, 0 ≤ g w) ∧ (∀ w, g (-w) = g w) ∧ ft g 0 = 1 ∧ ∀ t : ℝ, |t| ≤ R → ‖ft g t - 1‖ < ε := by sorry
end OMA.S_mo_147183
