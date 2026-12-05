import Mathlib

/-!
# Concentration of functional of Gaussian random variable

Source: https://mathoverflow.net/questions/244891
Credit: @marcusbuffett

A finite-sample bound follows by truncating the exponential weight.
For a truncation threshold R, the bound consists of a variance term
R²/(n t²) and a tail term 4 E[(weight - R)₊]/t. It uses the stated
Gaussian mean identity and the first moment of the untruncated weight.
-/

open MeasureTheory ProbabilityTheory Matrix

namespace OMA.S_mo_244891

noncomputable def weight {d : ℕ} (P Q : Matrix (Fin d) (Fin d) ℝ)
    (x : EuclideanSpace ℝ (Fin d)) : ℝ :=
  let v := WithLp.ofLp x
  Real.exp (-(v ⬝ᵥ ((P⁻¹ - Q⁻¹) *ᵥ v)) / 2)

theorem main : ∀ (d n : ℕ) (P Q : Matrix (Fin d) (Fin d) ℝ),
    P.PosDef → Q.PosDef → 0 < n →
    let ν := multivariateGaussian 0 Q
    let μ := Measure.pi (fun _ : Fin n ↦ ν)
    let m := Real.sqrt P.det / Real.sqrt Q.det
    (∫ x, weight P Q x ∂ν) = m →
    ∀ (R t : ℝ), 0 < R → 0 < t →
    μ.real {samples | t ≤ |(∑ i, weight P Q (samples i)) / (n : ℝ) - m|} ≤
      R ^ 2 / ((n : ℝ) * t ^ 2) +
        4 * (∫ x, max (weight P Q x - R) 0 ∂ν) / t := by
  sorry

end OMA.S_mo_244891
