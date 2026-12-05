import Mathlib

/-!
# Solving a system of differential-like equations for reverse Euler-Maclaurin summation

Source: https://mathoverflow.net/questions/479063
Credit: @zarnab222-dev

The source studies Z := sum over n >= 1 of zeta(2n)/(2n)! and states that various equivalent
expressions can be obtained, for instance Z = sum over n >= 1 of (cosh(1/n) - 1) (its (EM2)).
This states the equality (EM1) = (EM2): the series of riemannZeta(2n)/(2n)! over n >= 1
(written with n + 1 for n in N) equals the real series of cosh(1/n) - 1 over n >= 1, viewed as
a complex number. Both series converge, so the tsums are their actual sums.
-/

namespace OMA.S_mo_479063

theorem main :
    ∑' n : ℕ, riemannZeta ((2 * (n + 1) : ℕ) : ℂ) / ((2 * (n + 1)).factorial : ℂ) =
      ((∑' n : ℕ, (Real.cosh (1 / ((n : ℝ) + 1)) - 1) : ℝ) : ℂ) := by
  sorry

end OMA.S_mo_479063
