import Mathlib

/-!
# Zeros of the integral of zeta across the critical strip

Source: https://mathoverflow.net/questions/94068 (Agno, 2012-04-14; CC BY-SA).
Credit: @Toolbloxindex

“Could it be proven that it only exists for $\sigma=\frac12$?” Every zero of
$f(s)=\int_s^{1-s}\zeta(x)\,\mathrm{d}x$ in the open critical strip has real part
$\frac12$.

Conventions: The variable $s$ is complex, with $\sigma=s.\mathrm{re}$ and arbitrary
real imaginary part. The open strip is $0<\sigma<1$. The contour stays within
the strip and is parameterized by the straight segment $s+u(1-2s)$ for real
$0\le u\le1$, oriented from $s$ to $1-s$. The definition uses Mathlib's
`riemannZeta` and the real interval integral of the complex-valued pullback,
including the complex derivative factor $1-2s$.

Not stated here: The numerical location and existence of the reported nonreal
zero, the behavior of $|f|$, the separate observation $f(1/2)=0$, and the comments
about primitives, derivatives, zeros outside the strip, and the corresponding
integral for the eta function and its series.
-/

namespace OMA.S_mo_94068

/-- The integral of Riemann zeta along the oriented segment from `s` to `1 - s`. -/
noncomputable def criticalStripIntegral (s : ℂ) : ℂ :=
  ∫ u in (0 : ℝ)..1, (1 - 2 * s) * riemannZeta (s + (u : ℂ) * (1 - 2 * s))

theorem main :
    ∀ s : ℂ, (0 < s.re ∧ s.re < 1 → (criticalStripIntegral s = 0 → s.re = 1 / 2)) := by
  sorry

end OMA.S_mo_94068
