import Mathlib.Analysis.SpecialFunctions.Integrals.Basic
import Mathlib.Tactic.FieldSimp
import Mathlib.Tactic.Linarith
import Mathlib.Tactic.Ring

/-!
# The interval Baran co-ball has a sinc profile

Xinpeng Huang, *Polynomial Spaces Are Locally Paley–Wiener: Local Spectral Geometry,
Sampling, and Interpolation*, Section 7.2, equation (31).
https://arxiv.org/abs/2611.25844

The Baran co-ball for the interval at an interior point has radius
`1 / sqrt (1 - x²)`. The Fourier transform of its uniform probability measure
is the sinc function at that radius times the frequency, with value one at zero.
-/

namespace OMA.S_arxiv_2611_25844

noncomputable def radius (x : ℝ) : ℝ := 1 / Real.sqrt (1 - x ^ 2)

theorem main : ∀ (x z : ℝ), x ∈ Set.Ioo (-1 : ℝ) 1 →
    (∫ ξ in -radius x..radius x, Complex.exp ((z * ξ : ℝ) * Complex.I)) /
        (2 * (radius x : ℂ)) =
      (Real.sinc (z / Real.sqrt (1 - x ^ 2)) : ℂ) := by
  sorry

end OMA.S_arxiv_2611_25844
