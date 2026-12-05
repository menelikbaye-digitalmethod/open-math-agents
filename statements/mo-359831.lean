import Mathlib.Analysis.Distribution.Sobolev
import Mathlib.Analysis.Fourier.Inversion
import Mathlib.Analysis.Fourier.FourierTransformDeriv

open MeasureTheory
open scoped FourierTransform

namespace OMA.S_mo_359831

/--
For `s > 1 / 2`, continuous functions vanishing outside `(1, 2)` satisfy the `L^∞` Sobolev
embedding `‖u‖_∞ ≤ C ‖u‖_{Ḣ^s}`. At the critical exponent `s = 1 / 2`, no such constant exists
even for the stronger inhomogeneous `H^{1/2}` norm.
-/
theorem main :
    (∀ (s : ℝ), 1 / 2 < s → ∃ (C : ℝ), 0 < C ∧
      ∀ (u : ℝ → ℂ), Continuous u → (∀ (x : ℝ), x ∉ Set.Ioo (1 : ℝ) 2 → u x = 0) →
        Integrable (fun ξ : ℝ => |ξ| ^ (2 * s) * ‖𝓕 u ξ‖ ^ 2) →
        ∀ (x : ℝ), ‖u x‖ ≤ C * Real.sqrt (∫ ξ : ℝ, |ξ| ^ (2 * s) * ‖𝓕 u ξ‖ ^ 2)) ∧
    (∀ (C : ℝ), ∃ (u : ℝ → ℂ), Continuous u ∧ (∀ (x : ℝ), x ∉ Set.Ioo (1 : ℝ) 2 → u x = 0) ∧
      Integrable (fun ξ : ℝ => (1 + |ξ|) * ‖𝓕 u ξ‖ ^ 2) ∧
      ∃ (x : ℝ), C * Real.sqrt (∫ ξ : ℝ, (1 + |ξ|) * ‖𝓕 u ξ‖ ^ 2) < ‖u x‖) := by
  sorry

end OMA.S_mo_359831
