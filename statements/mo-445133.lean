import Mathlib.Analysis.Convex.Extreme
import Mathlib.Probability.Distributions.Gaussian.Real

/-!
# Efron's identity for the convex hull of bivariate normal random points

Source: https://mathoverflow.net/questions/445133 (Mikhail Tikhomirov, 20 Apr 2023).

Let `n ≥ 2`, let `p₁, ..., p_n ∈ ℝ²` be i.i.d. standard bivariate normal random points, and let
`X_n` be the number of vertices (extreme points) of the convex hull of `{p₁, ..., p_n}`. Then
`E[X_n] = 2 * √π * E[M_n]`, where `M_n = max(Z₁, ..., Z_n)` is the maximum of `n` i.i.d.
standard normal random variables.
-/

namespace OMA.S_mo_445133

open MeasureTheory ProbabilityTheory

/-- Efron's identity: for `n ≥ 2` i.i.d. bivariate standard normal points `p₁, ..., p_n ∈ ℝ²`,
the expected number of vertices of their convex hull equals `2 * √π` times the expected maximum
of `n` i.i.d. standard normal random variables. -/
theorem main :
    ∀ (n : ℕ) (_hn : 2 ≤ n),
      let ν : Measure (ℝ × ℝ) := (gaussianReal 0 1).prod (gaussianReal 0 1)
      let μ : Measure (Fin n → ℝ × ℝ) := Measure.pi (fun _ => ν)
      let μ₁ : Measure (Fin n → ℝ) := Measure.pi (fun _ => gaussianReal 0 1)
      (∫ p : Fin n → ℝ × ℝ,
        (((convexHull ℝ (Set.range p)).extremePoints ℝ).ncard : ℝ) ∂μ) =
      2 * Real.sqrt Real.pi *
        (∫ Z : Fin n → ℝ,
          (Finset.univ.sup' ⟨⟨0, by omega⟩, Finset.mem_univ _⟩ Z) ∂μ₁) := by
  sorry

end OMA.S_mo_445133
