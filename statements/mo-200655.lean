import Mathlib

/-!
# Uniform convergence of the partial sums in Poisson summation

Source: https://mathoverflow.net/questions/200655
-/

open Filter Set

namespace OMA.S_mo_200655

noncomputable def partialSum (f : ℝ → ℝ) (N : ℕ) (x : ℝ) : ℝ :=
  f 0 + 2 * ∑ k ∈ Finset.range N, f (((k : ℝ) + 1) * x)

noncomputable def gaussianDifference (μ x : ℝ) : ℝ :=
  x ^ 2 * Real.exp (-(Real.pi ^ 2) * x ^ 2) -
    μ * (x ^ 2 * μ ^ 2) * Real.exp (-(Real.pi ^ 2) * μ ^ 2 * x ^ 2)

theorem main :
    (∀ f : ℝ → ℝ,
      (∃ g, TendstoUniformlyOn (partialSum f) g atTop (Ioi 0)) ↔
        ∀ x > 0, f x = 0) ∧
    (∀ μ : ℝ, 0 < μ →
      (∀ x > 0, Summable (fun k : ℕ => gaussianDifference μ (((k : ℝ) + 1) * x))) ∧
      ((∃ g, TendstoUniformlyOn (partialSum (gaussianDifference μ)) g atTop (Ioi 0)) ↔
        μ = 1)) := by sorry

end OMA.S_mo_200655
