import Mathlib

/-!
# A Mellin-type contour integral with kernel `1 / (s sin(π s))`

Source: https://mathoverflow.net/questions/344376

The question asks to evaluate
`f(x) = lim_{T → ∞} i ∫_{-1/2 - iT}^{-1/2 + iT} (x - 1)^s / 2^(s+1) * 1 / sin(π s) ds / s`
(and whether a Mellin transform can be used to do so).

The answer on MathOverflow rewrites the integral, via `s ↦ -s`, as an inverse Mellin
transform along the line `Re s = 1/2` and evaluates it by summing residues at the poles
`s = 0` (double) and `s = -n`, `n ≥ 1`, obtaining a closed form of the shape `log(1 + c / y)`
with `y = x - 1`. Carrying out this computation carefully (the posted answer contains
slips in the constant factors and in the sign of an exponent of `2`) gives, for real
`x > 1`,
`f(x) = -log(1 + 2 / (x - 1)) = log((x - 1) / (x + 1))`;
this value was also confirmed numerically.  This closed form is what is formalized.

Conventions.
* `x` is real with `x > 1`, so that `x - 1 > 0` and `(x - 1)^s` is unambiguous; it is
  the complex power `Complex.cpow` with the principal branch, which agrees with the real
  power on positive reals.  This is the natural domain of the Mellin transform in the
  variable `x - 1`.
* The contour integral over the vertical segment from `-1/2 - iT` to `-1/2 + iT` is
  parametrized as `s = -1/2 + i t`, `ds = i dt`, `t ∈ [-T, T]`.
* The limit `T → ∞` is taken along real `T`, as in the question.
-/

namespace OMA.S_mo_344376

open Complex Filter Topology

/-- The integrand `(x - 1)^s / 2^(s+1) * 1 / sin(π s) * 1 / s`. -/
noncomputable def integrand (x : ℝ) (s : ℂ) : ℂ :=
  ((x : ℂ) - 1) ^ s / (2 : ℂ) ^ (s + 1) / Complex.sin (Real.pi * s) / s

/-- `i ∫_{-1/2 - iT}^{-1/2 + iT} integrand x s ds`, with `s = -1/2 + i t`, `ds = i dt`. -/
noncomputable def truncated (x T : ℝ) : ℂ :=
  I * ∫ t in (-T)..T, integrand x ((-1 / 2 : ℂ) + t * I) * I

theorem main : ∀ x : ℝ, 1 < x →
    Tendsto (fun T : ℝ => truncated x T) atTop
      (𝓝 ((Real.log ((x - 1) / (x + 1)) : ℝ) : ℂ)) := by
  sorry

end OMA.S_mo_344376
