import Mathlib

namespace OMA.S_arxiv_2407_12218

open Filter
open scoped Topology BigOperators

/-- Variance of the jump count on ordered full binary trees with n + 1 internal vertices. -/
noncomputable def jumpVariance (n : ℕ) : ℝ :=
  (n : ℝ) * (n + 2) / (8 * n + 4)

/-- Centered characteristic function of Krandick's jump count under the uniform tree law.
The binomial transform evaluates the unary-node weight polynomial at twice the cosine. -/
noncomputable def jumpChar (n : ℕ) (u : ℝ) : ℝ :=
  ∑ j ∈ Finset.range (n + 1),
    (n.choose j : ℝ) * catalan (n - j + 1) / catalan (n + 1) *
      (2 * Real.cos (u / 2) - 2) ^ j

/-- Asymptotic normality in the characteristic-function formulation. -/
theorem main :
    ∀ t : ℝ, Tendsto (fun n : ℕ => jumpChar n (t / Real.sqrt (jumpVariance n)))
      atTop (𝓝 (Real.exp (-(t ^ 2) / 2))) := by sorry

end OMA.S_arxiv_2407_12218
