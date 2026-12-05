import Mathlib

/-!
# Convolution of an L^p function's modulus with a Gaussian is nowhere locally constant

Let `v ∈ L^p(ℝ^d)` (`1 ≤ p < ∞`) be a nonzero function (`v` is not a.e. zero), and define
`u(x) = (|v| * φ)(x) = ∫ y, |v y| * φ(x - y)`, where `φ(x) = c * exp (-‖x‖^2)` with `c > 0`
chosen so that `‖φ‖_{L^1} = 1`. Then `u` is nowhere locally constant: there do not exist
`a ∈ ℝ^d` and `r > 0` such that `u x = u a` for all `x ∈ Metric.ball a r`.

Note: `[NeZero d]` excludes the degenerate zero-dimensional space `ℝ^0`, which is a single point.

Source: https://mathoverflow.net/questions/437639
Credit: @CydeWeys
-/

namespace OMA.S_mo_437639

open MeasureTheory
open scoped ENNReal

/-- The normalized Gaussian kernel `φ(x) = c * exp (-‖x‖^2)` on `ℝ^d`. -/
noncomputable def gaussianKernel {d : ℕ} (c : ℝ) (x : EuclideanSpace ℝ (Fin d)) : ℝ :=
  c * Real.exp (-‖x‖ ^ 2)

/-- The convolution `(|v| * φ)(x) = ∫ y, |v y| * φ(x - y)`. -/
noncomputable def convAbsGaussian {d : ℕ} (v : EuclideanSpace ℝ (Fin d) → ℝ)
    (c : ℝ) (x : EuclideanSpace ℝ (Fin d)) : ℝ :=
  ∫ y, |v y| * gaussianKernel c (x - y)

/-- For any nonzero `v ∈ L^p(ℝ^d)` (`1 ≤ p < ∞`, `d ≥ 1`) and normalized Gaussian kernel `φ`,
the convolution `|v| * φ` is nowhere locally constant. -/
theorem main :
    ∀ (d : ℕ) [NeZero d] (p : ℝ≥0∞), 1 ≤ p → p ≠ ⊤ →
      ∀ (v : EuclideanSpace ℝ (Fin d) → ℝ), MemLp v p volume → ¬ v =ᵐ[volume] 0 →
      ∀ (c : ℝ), 0 < c → (∫ x : EuclideanSpace ℝ (Fin d), gaussianKernel c x) = 1 →
      ¬ ∃ (a : EuclideanSpace ℝ (Fin d)) (r : ℝ), 0 < r ∧
        ∀ x ∈ Metric.ball a r, convAbsGaussian v c x = convAbsGaussian v c a := by
  sorry

end OMA.S_mo_437639
