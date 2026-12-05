import Mathlib

/-!
# Remainder term in an integral linked to the Riemann zeta function

Source: https://mathoverflow.net/questions/312770
Credit: @zarnab222-dev

The source begins: it is trivial to show that for k >= 2 integral we have
zeta(k) = (1/(k-1)!) integral from 0 to infinity of t^(k-1)/(e^t - 1) dt (valid in fact also for
complex k with Re(k) > 1). This states the complex form of that identity: for every complex s
with real part greater than 1, riemannZeta s = (1 / Gamma s) times the integral over (0, infinity)
of t^(s-1)/(e^t - 1) dt, where t^(s-1) is the complex power of the positive real t. For s = k an
integer, Gamma k = (k-1)!. The source's actual question (the asymptotics of a remainder term) is
not addressed.
-/

namespace OMA.S_mo_312770

theorem main : ∀ s : ℂ, 1 < s.re →
    riemannZeta s = 1 / Complex.Gamma s *
      ∫ t in Set.Ioi (0 : ℝ), (t : ℂ) ^ (s - 1) / ((Real.exp t - 1 : ℝ) : ℂ) := by
  sorry

end OMA.S_mo_312770
