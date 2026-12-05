import Mathlib

namespace OMA.S_mo_312724

open MeasureTheory FourierTransform

/-- Two-dimensional Euclidean space `ℝ²`. -/
abbrev R2 := EuclideanSpace ℝ (Fin 2)

/-- Coordinatewise inclusion `ℝᵈ → ℂᵈ` for taking the Fourier transform of real vector fields. -/
noncomputable def toComplex {d : ℕ} (v : EuclideanSpace ℝ (Fin d)) : EuclideanSpace ℂ (Fin d) :=
  WithLp.toLp 2 (fun r => (v r : ℂ))

/-- Homogeneous fractional derivative `D^β u = (-Δ)^{β/2} u` of a Schwartz vector function
`u : 𝓢(ℝ², ℝᵈ)`, defined via the Fourier multiplier `(2π‖ξ‖)^β`. -/
noncomputable def fracDeriv {d : ℕ} (β : ℝ)
    (u : SchwartzMap R2 (EuclideanSpace ℝ (Fin d))) : R2 → EuclideanSpace ℂ (Fin d) :=
  𝓕⁻ (fun ξ : R2 => (((2 * Real.pi * ‖ξ‖) ^ β : ℝ) : ℂ) • 𝓕 (fun y => toComplex (u y)) ξ)

/-- MathOverflow #312724 (Fractional embedding inequality with `L^∞` norm):
For a vector function `u` on `ℝ²` and `q > 2`, does the fractional interpolation inequality
`‖Du‖_{L^∞(ℝ²)} ≤ C ‖Du‖_{L^q(ℝ²)}^{1 - α} ‖D^β u‖_{L^q(ℝ²)}^α` hold whenever `β > 1 + 2/q`,
where `α = 2 / (q (β - 1)) ∈ (0, 1)` is determined by scaling? -/
theorem main :
    ∀ (d : ℕ) (q β : ℝ),
      1 ≤ d →
      2 < q →
      1 + 2 / q < β →
      ∃ C : ℝ, 0 < C ∧
        ∀ u : SchwartzMap R2 (EuclideanSpace ℝ (Fin d)),
          let α : ℝ := 2 / (q * (β - 1))
          eLpNorm (fun x => fderiv ℝ u x) ⊤ volume ≤
            ENNReal.ofReal C *
              (eLpNorm (fun x => fderiv ℝ u x) (ENNReal.ofReal q) volume) ^ (1 - α) *
              (eLpNorm (fracDeriv β u) (ENNReal.ofReal q) volume) ^ α := by
  sorry

end OMA.S_mo_312724
