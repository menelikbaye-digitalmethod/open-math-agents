import Mathlib

namespace OMA.S_mo_283646

/-- https://mathoverflow.net/questions/283646
For the standard forward-time test function f(t,x)=x²−t, the operator
∂t + (1/2)∂xx vanishes, while ∂t − (1/2)∂xx equals −2. This checks the
sign in the question's proposed criterion; it does not formalize Itô's
formula or a Brownian martingale.
Formalization: AI-generated with Codex, submitted by @Genbox. -/
theorem main : ∀ t x : ℝ,
    deriv (fun s : ℝ => x ^ 2 - s) t +
      (deriv (deriv (fun y : ℝ => y ^ 2 - t)) x) / 2 = 0 ∧
    deriv (fun s : ℝ => x ^ 2 - s) t -
      (deriv (deriv (fun y : ℝ => y ^ 2 - t)) x) / 2 = -2 := by
  sorry

end OMA.S_mo_283646