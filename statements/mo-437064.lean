import Mathlib

/-!
# Convolution of a Gaussian with the maximum of Gaussian draws

Source: https://mathoverflow.net/questions/437064

Completing the square turns the convolution into a single Gaussian
expectation of a power of the original Gaussian CDF. Restricting that
expectation to an interval gives a lower approximation with an explicit
error bounded by a Gaussian tail probability times the prefactor.
-/

namespace OMA.S_mo_437064

open Set MeasureTheory ProbabilityTheory
open scoped ENNReal NNReal

noncomputable def cdf (v : ℝ≥0) (s : ℝ) : ℝ≥0∞ :=
  gaussianReal 0 v (Iic s)

noncomputable def convolution (v : ℝ≥0) (r : ℕ) (d : ℝ) : ℝ≥0∞ :=
  ∫⁻ x : ℝ, gaussianPDF 0 v x *
    ((r + 1 : ℕ) * gaussianPDF 0 v (x + d) * (cdf v (x + d)) ^ r)

theorem main : ∀ (v : ℝ≥0), v ≠ 0 → ∀ (r : ℕ) (d : ℝ),
    let ν := gaussianReal (-d / 2) (v / 2)
    let C := (r + 1 : ℕ) * gaussianPDF 0 (2 * v) d
    let f := fun x => cdf v (x + d) ^ r
    convolution v r d = C * (∫⁻ x, f x ∂ν) ∧
    ∀ S : Set ℝ, MeasurableSet S →
      C * (∫⁻ x in S, f x ∂ν) ≤ convolution v r d ∧
      convolution v r d ≤ C * (∫⁻ x in S, f x ∂ν) + C * ν Sᶜ := by
  sorry

end OMA.S_mo_437064
