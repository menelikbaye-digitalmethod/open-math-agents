import Mathlib

/-!
# Maxima of triangular arrays of Student-t random variables

Royi Jacobovic, *Asymptotic comparison of two-stage selection procedures under
quasi-Bayesian framework*, arXiv:1812.10742v1, Section 4. The question about
`h₁ₖ` asks for the limiting law of the maximum of a row of `k` independent
Student-t variables with a common, diverging number of degrees of freedom.
-/

namespace OMA.S_arxiv_1812_10742

open Filter MeasureTheory Set
open scoped Topology

noncomputable def densityKernel (ν x : ℝ) : ℝ :=
  (1 + x ^ 2 / ν) ^ (-(ν + 1) / 2)

noncomputable def kernelTail (ν x : ℝ) : ℝ :=
  ∫ y in Ioi x, densityKernel ν y

/-- The Student-t cumulative distribution function. The kernel is even,
so twice its integral on the positive half-line is the normalization. -/
noncomputable def studentCDF (ν x : ℝ) : ℝ :=
  1 - kernelTail ν x / (2 * kernelTail ν 0)

/-- The distribution function of the normalized row maximum converges to
Gumbel for every diverging sequence of degrees of freedom. -/
theorem main :
    ∀ ν : ℕ → ℕ, (∀ k, 0 < ν k) → Tendsto ν atTop atTop →
      ∃ (location scale : ℕ → ℝ), (∀ k, 0 < scale k) ∧ ∀ x : ℝ,
        Tendsto (fun k : ℕ => studentCDF (ν k) (location k + scale k * x) ^ k)
          atTop (𝓝 (Real.exp (-Real.exp (-x)))) := by sorry

end OMA.S_arxiv_1812_10742
