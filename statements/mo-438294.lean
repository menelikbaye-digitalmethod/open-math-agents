import Mathlib

/-!
# Algebraic independence of `π` and `e^{πi√d}`

Source: https://mathoverflow.net/questions/438294
Credit: @petepp2

Nesterenko proved that `π` and `e^{π√d}` are algebraically independent for every positive
square-free integer `d`. Is it known whether `π` and `e^{πi√d}` are algebraically independent for
square-free `d ∈ ℕ`? (This follows from Schanuel's conjecture.)

We state the algebraic independence over `ℚ` for every square-free `d ≥ 2` (for `d = 1`,
`e^{πi} = -1` is algebraic).
-/

namespace OMA.S_mo_438294

/-- MathOverflow 438294: `π` and `e^{πi√d}` are algebraically independent for square-free
`d ≥ 2`. -/
theorem main : ∀ d : ℕ, 2 ≤ d → Squarefree d →
    AlgebraicIndependent ℚ
      ![(Real.pi : ℂ), Complex.exp ((Real.pi : ℂ) * Complex.I * (Real.sqrt d : ℂ))] := by
  sorry

end OMA.S_mo_438294
