import Mathlib

/-!
# Wilson's theorem and the Zeta function

Source: https://mathoverflow.net/questions/72255
Credit: @zarnab222-dev

The asker rewrites Wilson's theorem with the Gamma function and the cosine,
P(s) = cos((pi/2) * (Gamma(s) + 1)/s), and asserts: this function has unique
integer zeros only when s is a prime number. Stated here: for every positive
integer s, P(s) = 0 holds exactly when s is prime. Conventions: s ranges over
the positive integers (cast to the reals), Gamma is Mathlib's real Gamma function.
-/

namespace OMA.S_mo_72255

/-- The asker's function P(s) = cos((pi/2) * (Gamma(s) + 1)/s). -/
noncomputable def P (s : ℝ) : ℝ := Real.cos (Real.pi / 2 * ((Real.Gamma s + 1) / s))

theorem main : ∀ s : ℕ, 1 ≤ s → (P (s : ℝ) = 0 ↔ s.Prime) := by
  sorry

end OMA.S_mo_72255
