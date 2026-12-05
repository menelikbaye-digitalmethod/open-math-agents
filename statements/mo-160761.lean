import Mathlib

open MeasureTheory Set
open scoped ContDiff FourierTransform

namespace OMA.S_mo_160761

/-- The inhomogeneous Sobolev norm of order `s` on the real line for smooth compactly
supported functions, using the Fourier transform and Bessel weight conventions of Mathlib. -/
noncomputable def sobolevNorm (s : ℝ) (w : ℝ → ℂ) : ℝ :=
  Real.sqrt (∫ ξ : ℝ, (1 + ξ ^ 2) ^ s * ‖𝓕 w ξ‖ ^ 2)

/-- The endpoint estimate in MathOverflow 160761 fails for each `s < -1/2`.
Here support means the closed support, and smoothness is expressed by `ContDiff ℝ ∞`.
Piero D'Ancona's answer (https://mathoverflow.net/a/164724) uses a smooth delta sequence. -/
theorem main :
    ∀ s : ℝ, s < -(1 / 2) →
      ¬ ∃ C : ℝ, 0 < C ∧
        ∀ (r : ℝ), 0 < r → ∀ w : ℝ → ℂ, ContDiff ℝ ∞ w →
          tsupport w ⊆ Ioo (-r) r →
            sobolevNorm s w ≤ r ^ (-(1 / 2) - s) * C * sobolevNorm (-(1 / 2)) w := by
  sorry

end OMA.S_mo_160761
