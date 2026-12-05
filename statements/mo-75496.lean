import Mathlib

/-!
The question asks about a consequence of a modified form of Young's inequality. This file states
the classical Young inequality it starts from: ab ≤ aᵖ/p + b^q/q for real a, b ≥ 0 and conjugate
exponents p, q (Real.HolderConjugate p q: 1 < p and 1/p + 1/q = 1).

Source: https://mathoverflow.net/questions/75496
-/

namespace OMA.S_mo_75496

/-- Young's inequality for nonnegative reals and conjugate exponents. -/
theorem main : ∀ a b p q : ℝ, 0 ≤ a → 0 ≤ b → p.HolderConjugate q →
    a * b ≤ a ^ p / p + b ^ q / q := by
  sorry

end OMA.S_mo_75496
