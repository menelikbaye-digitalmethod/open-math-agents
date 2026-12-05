import Mathlib

/-!
# An inequality possibly of isoperimetric nature

Source: https://mathoverflow.net/questions/484988
Credit: @jarrettbranch

The asker suspects an isoperimetric interpretation and asks: for `θ ∈ BV(S^1)`, *is it true that
`(∫_{S^1} cos θ(s) ds)^2 + (∫_{S^1} √(sin^2 θ(s) + θ'(s)^2) ds)^2 ≥ 4π^2`?* (Equality holds for
constant `θ` and for `θ ∈ {0, π}` switching at `s = 0, π`.)

Conventions:
* `S^1` is `ℝ/2πℤ`; `θ` is taken continuously differentiable and `2π`-periodic, and the integrals
  are over `[0, 2π]`. This is the smooth case of the question (BV functions with jumps, such as the
  second equality case, are limits of smooth ones, for which the inequality is the main content).
* `main` states the inequality for such `θ`.
-/

namespace OMA.S_mo_484988

/-- The inequality of mo-484988, for smooth periodic `θ`. -/
theorem main : ∀ θ : ℝ → ℝ, ContDiff ℝ 1 θ → Function.Periodic θ (2 * Real.pi) →
    4 * Real.pi ^ 2 ≤ (∫ s in (0 : ℝ)..(2 * Real.pi), Real.cos (θ s)) ^ 2 +
      (∫ s in (0 : ℝ)..(2 * Real.pi), Real.sqrt (Real.sin (θ s) ^ 2 + deriv θ s ^ 2)) ^ 2 := by
  sorry

end OMA.S_mo_484988
