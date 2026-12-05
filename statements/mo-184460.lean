import Mathlib

/-!
# Total variation and Hellinger distance inequality between truncated Gaussians

Source: https://mathoverflow.net/questions/184460
Credit: @koolkao

Question (Alexander, MathOverflow 184460, 2014; CC BY-SA 3.0). We know that the total variation
distance `d_TV(P,Q) = (1/2) ‖P - Q‖₁` between any two distributions `P` and `Q` is lower bounded by
their squared Hellinger distance `d_H²(P,Q) = (1/2) ‖√P - √Q‖₂²`, that is `d_H²(P,Q) ≤ d_TV(P,Q)`.
When `P` and `Q` are Gaussian, `N(-μ,1)` and `N(μ,1)`, `μ ∈ ℝ`, truncated in the interval `[a,b]`,
`a, b ∈ ℝ`, the following tighter bound seems to hold: `d_H²(P,Q) ≤ d_H(P,Q) ≤ d_TV(P,Q)`.
[…] I could not prove that it holds for all parameters `a, b` and `μ`.

`main` states that the chain holds for all `μ` and all `a < b`; a disproof is a choice of
`μ, a < b` where it fails.

Translation choices:
* both laws are absolutely continuous, so `P` and `Q` are represented by their densities with
  respect to Lebesgue measure, and `‖·‖₁`, `‖·‖₂` are the `L¹`, `L²` norms of densities;
* `N(m,1)` truncated to `[a,b]` has density `1[a ≤ x ≤ b] φ_m(x) / ∫_{[a,b]} φ_m`, where
  `φ_m = gaussianPDFReal m 1` is the `N(m,1)` density (`truncGaussian m a b`);
* `dTV p q = (1/2) ∫ |p - q|` and `dH p q = ((1/2) ∫ (√p - √q)²)^{1/2}`, as in the source;
* `a < b`: the truncation to `[a,b]` is undefined when `a ≥ b` (the interval has measure zero).
-/

namespace OMA.S_mo_184460

open MeasureTheory

/-- The density of `N(m, 1)` truncated to the interval `[a, b]`. -/
noncomputable def truncGaussian (m a b : ℝ) (x : ℝ) : ℝ :=
  (Set.Icc a b).indicator (ProbabilityTheory.gaussianPDFReal m 1) x /
    ∫ y in Set.Icc a b, ProbabilityTheory.gaussianPDFReal m 1 y

/-- Total variation distance of two densities: `(1/2) ‖p - q‖₁`. -/
noncomputable def dTV (p q : ℝ → ℝ) : ℝ := (1 / 2) * ∫ x, |p x - q x|

/-- Hellinger distance of two densities: `d_H = ((1/2) ‖√p - √q‖₂²)^{1/2}`. -/
noncomputable def dH (p q : ℝ → ℝ) : ℝ := Real.sqrt ((1 / 2) * ∫ x, (Real.sqrt (p x) - Real.sqrt (q x)) ^ 2)

/-- For `P = N(-μ,1)` and `Q = N(μ,1)` truncated to `[a,b]`: `d_H² ≤ d_H ≤ d_TV`. -/
theorem main :
    ∀ μ a b : ℝ, a < b →
      dH (truncGaussian (-μ) a b) (truncGaussian μ a b) ^ 2 ≤
          dH (truncGaussian (-μ) a b) (truncGaussian μ a b) ∧
        dH (truncGaussian (-μ) a b) (truncGaussian μ a b) ≤
          dTV (truncGaussian (-μ) a b) (truncGaussian μ a b) := by
  sorry

end OMA.S_mo_184460
