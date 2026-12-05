import Mathlib

/-!
Source: https://mathoverflow.net/questions/315197
Credit: @joaonevess

The question asks:
Is there an approximation for
$$K_{x-1/2}(\alpha); x \gg 0$$

The sole posted answer gives formula [A]:
$$K_y(a) \sim \tfrac12 e^{-r+ys}\sqrt{\pi/(2r)}
  (1+\operatorname{erf}(\sqrt{r/2}s)),$$
where r = √(a² + y²) and s = arsinh(y/a). We use that formula including
the error-function factor.

The input x tends to infinity through the positive integers, y = x − 1/2,
and a = α is any fixed positive real argument. The limit along ℕ is
insensitive to the value at x = 0. The asymptotic equivalence means the
quotient tends to 1. The modified Bessel function K uses its classical
integral representation for positive real argument, as in the answer.
The integral is the Lebesgue integral over t > 0. The error function is
the signed interval integral of exp(−t²) from 0 to its argument, with
factor 2/√π. The calculation of the rescaled kernel and the resulting
Gaussian normalization were checked in Lean in the scratch proof.
-/

namespace OMA.S_mo_315197

open Filter MeasureTheory Set
open scoped Topology

noncomputable def besselK (a y : ℝ) : ℝ :=
  ∫ t in Ioi (0 : ℝ), Real.exp (-a * Real.cosh t) * Real.cosh (y * t)

noncomputable def erf (z : ℝ) : ℝ :=
  2 / Real.sqrt Real.pi * ∫ t in (0 : ℝ)..z, Real.exp (-(t ^ 2))

noncomputable def radius (a y : ℝ) := Real.sqrt (a ^ 2 + y ^ 2)

noncomputable def saddle (a y : ℝ) := Real.arsinh (y / a)

noncomputable def approximation (a y : ℝ) : ℝ :=
  let r := radius a y
  let s := saddle a y
  1 / 2 * Real.exp (-r + y * s) * Real.sqrt (Real.pi / (2 * r)) *
    (1 + erf (Real.sqrt (r / 2) * s))

theorem main :
    ∀ a : ℝ, 0 < a →
      Tendsto (fun x : ℕ =>
        besselK a ((x : ℝ) - 1 / 2) / approximation a ((x : ℝ) - 1 / 2)) atTop (𝓝 1) := by
  sorry

end OMA.S_mo_315197

