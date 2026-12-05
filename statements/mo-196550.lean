import Mathlib

/-!
# Zeros of `ζ(s/a) ± ζ((1 - s)/a)` on the critical line

Source: https://mathoverflow.net/questions/196550
Credit: @petepp2

For real `a`, numerical evidence strongly suggests that the complex zeros of
`ζ(s/a) ± ζ((1 - s)/a)` in the critical strip all lie on `Re(s) = 1/2` when `a < 0` or `a ≥ 1`
(there are finitely many other complex zeros, outside the strip). The question asks for an
explanation or a counterexample.

We state the observed phenomenon: for `a < 0` or `a ≥ 1`, both signs, every non-real zero `s` with
`0 < Re(s) < 1` has `Re(s) = 1/2`.
-/

namespace OMA.S_mo_196550

/-- MathOverflow 196550. -/
theorem main : ∀ a : ℝ, (a < 0 ∨ 1 ≤ a) → ∀ ε : ℂ, (ε = 1 ∨ ε = -1) →
    ∀ s : ℂ, 0 < s.re → s.re < 1 → s.im ≠ 0 →
      riemannZeta (s / a) + ε * riemannZeta ((1 - s) / a) = 0 → s.re = 1 / 2 := by
  sorry

end OMA.S_mo_196550
