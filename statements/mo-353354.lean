import Mathlib.MeasureTheory.Integral.Bochner.Basic
import Mathlib.MeasureTheory.Constructions.Pi
import Mathlib.MeasureTheory.Measure.Lebesgue.Basic
import Mathlib.Analysis.SpecialFunctions.Trigonometric.Basic
import Mathlib.Analysis.SpecialFunctions.Sqrt

/-!
# Gaussian/Rademacher expectation (MathOverflow 353354)
Source: https://mathoverflow.net/questions/353354/bounding-an-expectation-involving-i-i-d-standard-gaussians-and-rademacher

The square goes *outside* the Rademacher mean, as clarified by the author.
Here “small when the parameter is small, in large dimension” means uniform
vanishing in absolute value as n*g^4*d → 0 and d → ∞, subject to the other bounds.
-/

open scoped BigOperators
open MeasureTheory
namespace OMA.S_mo_353354

abbrev Sample (n d : ℕ) := Fin n → Fin d → ℝ
abbrev Signs (d : ℕ) := Fin d → Bool

def sign (b : Bool) : ℝ := if b then 1 else -1

noncomputable def gaussianDensity {n d : ℕ} (X : Sample n d) : ℝ :=
  ∏ j, ∏ i, Real.exp (-(X j i)^2 / 2) / Real.sqrt (2 * Real.pi)

noncomputable def rademacherMean {n d : ℕ} (g : ℝ) (X : Sample n d) : ℝ :=
  (∑ z : Signs d, ∏ j, (1 + g * ∑ i, X j i * sign (z i))) / (2 : ℝ)^d

noncomputable def phi (g : ℝ) (d n : ℕ) : ℝ :=
  -1 + Real.exp ((n : ℝ) * g^2 * d / 2) *
    (∫ X : Sample n d, gaussianDensity X *
      (rademacherMean g X)^2 /
        (∏ i, Real.cosh (g * ∑ j, X j i))
      ∂(Measure.pi (fun _ : Fin n => Measure.pi (fun _ : Fin d => (volume : Measure ℝ)))))

/-- Epsilon-delta interpretation of the informal asymptotic claim in the source. -/
theorem main :
∀ ε : ℝ, 0 < ε → ∃ δ : ℝ, 0 < δ ∧
    ∃ D : ℕ, ∀ (d n : ℕ) (g : ℝ),
      D ≤ d → 0 < n → 0 < g → g ≤ 1 →
      g^2 * d ≤ 1 → (n : ℝ) * g^4 * d < δ → |phi g d n| < ε := by
  sorry

end OMA.S_mo_353354
