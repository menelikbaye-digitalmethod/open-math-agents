import Mathlib

/-!
# A Mellin-like transform of a Whittaker (K-Bessel) function

Source: https://mathoverflow.net/questions/295345

Question (MathOverflow 295345, 2018). In computing the `L^2` inner product of a non-holomorphic
Eisenstein series with a Poincare series, the integral
`∫_0^∞ e^{-2π m y} y^{s+1/2} K_{s-1/2}(2π|m|y) dy/y`
appears, where `K_{s-1/2}(2π|m|y)`, "the Whittaker function", is defined by
`K_{s-1/2}(2π|m|y) = ∫_0^∞ t^{s-1/2} e^{-(t+1/t)π|m|y} dt/t`.
The asker wants resources or tips for computing this integral.

The question states no closed form, so the formalized claim is the evaluation itself: for `m > 0`
and `Re s > 0` the iterated integral converges and equals `Γ(s+1/2) / (2 s (π m)^(s+1/2))`.
The closed form is our own choice, not the asker's. As a control, for `m = s = 1` it is `1/(4π)`,
which agrees with a numerical evaluation of the question's own double integral.

## Conventions

* `m` is a real number with `0 < m`. The source does not say what `m` is; in the Poincare series
  setting it is a nonzero integer, so every positive integer is covered. The question's `|m|` is
  kept: `K` is evaluated at `2π|m|y`, while the factor `e^{-2π m y}` uses `m` itself. For
  `m < 0` the integral converges for no `s` (for `Re s > 0` the integrand behaves like
  `|m|^(-1/2) y^(s-1)` as `y → ∞`; for `Re s ≤ 0` it is not integrable near `0`).
* `s` is a complex number with `0 < Re s`. Together with `m > 0` this is the range in which the
  integral converges (for `Re s ≤ 0` the integrand is not integrable near `y = 0`).
* `y` and `t` range over `(0, ∞)`. All complex powers `x^z` are `Complex.cpow` with a positive real
  base `x`, i.e. the principal value `exp (z log x)`; `Real.pi` is `π`.
* `dy/y` and `dt/t` are the measures `(1/y) dy` and `(1/t) dt`: the integrand is divided by `y`
  (respectively `t`).
* The integrals are complex-valued Lebesgue (Bochner) integrals over `Set.Ioi 0`. Since a
  non-integrable function has Bochner integral `0`, `main` also asserts that the outer
  integrand is integrable; the closed form is nonzero.
* `whittakerK ν x = ∫_0^∞ t^ν e^{-(t+1/t) x/2} dt/t` is the question's `K` as a function of
  `ν = s - 1/2` and `x = 2π|m|y`, so that `x/2 = π|m|y`. It is twice the usual K-Bessel function
  `K_ν(x)`; we follow the question's definition.
-/

namespace OMA.S_mo_295345

/-- The function the question calls `K_ν(x)` ("the Whittaker function"):
`K_ν(x) = ∫_0^∞ t^ν e^{-(t + 1/t) x / 2} dt/t`. With `ν = s - 1/2` and `x = 2π|m|y` this is
exactly the question's `K_{s-1/2}(2π|m|y) = ∫_0^∞ t^{s-1/2} e^{-(t+1/t)π|m|y} dt/t`
(note `x / 2 = π|m|y`). -/
noncomputable def whittakerK (ν : ℂ) (x : ℝ) : ℂ :=
  ∫ t in Set.Ioi (0 : ℝ),
    (t : ℂ) ^ ν * Complex.exp (-(((t : ℂ) + 1 / (t : ℂ)) * ((x : ℂ) / 2))) / (t : ℂ)

/-- For `m > 0` and `Re s > 0` the integral
`∫_0^∞ e^{-2π m y} y^{s+1/2} K_{s-1/2}(2π|m|y) dy/y` converges (its integrand is Lebesgue
integrable on `(0, ∞)`) and equals `Γ(s + 1/2) / (2 s (π m)^(s + 1/2))`. -/
theorem main :
    ∀ (m : ℝ) (s : ℂ), 0 < m → 0 < s.re →
      MeasureTheory.IntegrableOn
        (fun y : ℝ => Complex.exp (-(2 * (Real.pi : ℂ) * (m : ℂ) * (y : ℂ))) *
          (y : ℂ) ^ (s + 1 / 2) * whittakerK (s - 1 / 2) (2 * Real.pi * |m| * y) / (y : ℂ))
        (Set.Ioi 0) ∧
      ∫ y in Set.Ioi (0 : ℝ), Complex.exp (-(2 * (Real.pi : ℂ) * (m : ℂ) * (y : ℂ))) *
          (y : ℂ) ^ (s + 1 / 2) * whittakerK (s - 1 / 2) (2 * Real.pi * |m| * y) / (y : ℂ) =
        Complex.Gamma (s + 1 / 2) / (2 * s * ((Real.pi * m : ℝ) : ℂ) ^ (s + 1 / 2)) := by
  sorry

end OMA.S_mo_295345
