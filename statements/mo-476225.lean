import Mathlib

/-!
# On a functional equation of Mahler?

Source: https://mathoverflow.net/questions/476225
Credit: @bry789123-star

The post takes the lacunary series f(z) = sum over n >= 0 of z^(2^n), holomorphic in the
open unit disk, and states that it satisfies the functional equation f(z^2) = f(z) - z.
This is stated here for every complex z with |z| < 1. The post's wider question (describing
all solutions of general Mahler-type functional equations) is not what is stated.
-/

namespace OMA.S_mo_476225

/-- The lacunary series `f z = ∑_{n ≥ 0} z ^ (2 ^ n)`. -/
noncomputable def f (z : ℂ) : ℂ := ∑' n : ℕ, z ^ (2 ^ n)

theorem main : ∀ z : ℂ, ‖z‖ < 1 → f (z ^ 2) = f z - z := by
  sorry

end OMA.S_mo_476225
