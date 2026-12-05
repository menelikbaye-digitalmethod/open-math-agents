import Mathlib

/-!
# Gaussian empirical log-density identity

For the standard normal density, the sum of n log-densities is a constant
minus half the sum of squared observations. This makes the quadratic
structure mentioned in the question explicit; no concentration bound or
probabilistic assumption is asserted.

Source: https://mathoverflow.net/questions/299405
Formalization: AI-generated with Codex, submitted by @Genbox.
-/

namespace OMA.S_mo_299405

noncomputable def density (x : ℝ) : ℝ := Real.exp (-x^2/2) / Real.sqrt (2*Real.pi)

theorem main : ∀ (n : ℕ) (x : ℕ → ℝ),
  (∑ i ∈ Finset.range n, Real.log (density (x i))) =
  -(n:ℝ)*Real.log (Real.sqrt (2*Real.pi)) - (∑ i ∈ Finset.range n, (x i)^2)/2 := by sorry

end OMA.S_mo_299405