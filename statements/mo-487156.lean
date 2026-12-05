import Mathlib

/-!
The question searches for Ramanujan-type series identities for log p. This file states the classical
series such identities are built from: for |x| < 1, Σ_{n ≥ 0} x^(n+1) / (n + 1) = −log(1 − x); at
x = 1/2 this gives log 2 = Σ_{n ≥ 1} 1 / (n 2ⁿ).

Source: https://mathoverflow.net/questions/487156
-/

namespace OMA.S_mo_487156

/-- The logarithm series. -/
theorem main : ∀ x : ℝ, |x| < 1 → HasSum (fun n : ℕ => x ^ (n + 1) / (n + 1)) (-Real.log (1 - x)) := by
  sorry

end OMA.S_mo_487156
