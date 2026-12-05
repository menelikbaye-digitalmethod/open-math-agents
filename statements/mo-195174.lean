import Mathlib

/-!
The question concerns metric Diophantine approximation of real numbers. This file states the
classical approximation theorem for every irrational ξ: there are infinitely many rationals q with
|ξ - q| < 1/(den q)².

Source: https://mathoverflow.net/questions/195174
-/

namespace OMA.S_mo_195174

/-- An irrational ξ has infinitely many rational approximations q with |ξ - q| < 1/den(q)². -/
theorem main : ∀ ξ : ℝ, Irrational ξ → {q : ℚ | |ξ - q| < 1 / (q.den : ℝ) ^ 2}.Infinite := by
  sorry

end OMA.S_mo_195174
