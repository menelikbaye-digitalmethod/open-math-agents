import Mathlib

/-!
# How to solve an optimization problem whose optimization variable is a function?

Source: https://mathoverflow.net/questions/446329

The question asks for an optimal probability density function (PDF) `f` on `[0, ∞)`. For a
given `b`, the program is

* minimize `C`
* subject to `1 + (b / x) * ∫_0^x f(t) dt ≤ C` for every `x ∈ [0, ∞)`,
* and `(1 / b) * (∫_0^x (t + b) f(t) dt + x * ∫_x^∞ f(t) dt) ≤ C` for every `x ∈ (b, ∞)`,
* and `∫_0^∞ f(t) dt = 1`,
* and `f(t) ≥ 0` for every `t ≥ 0`.

The asker does not know how to solve this functional optimization problem and asks for
systematic methods or general ideas.

## What is formalised

The question asks for methods, so it contains no claim to quote. What it poses mathematically is
the program above: find the optimal `f` and the optimal value of `C`. `main` is the solution of
that program (our own computation, not taken from the question): for every `b > 0` the least
value of `C` over all admissible pairs `(f, C)` is `1 + √2 / 2`, it is attained, and it is
attained by the uniform density `1 / (√2 * b)` on `[0, √2 * b]` (`optDensity b`). Formally,
`IsLeast {C | ∃ f, Feasible b f C} (1 + √2 / 2)` together with
`Feasible b (optDensity b) (1 + √2 / 2)`. Uniqueness of the minimiser is not asserted.

## Conventions and reading choices

* `b` is a positive real parameter: the question divides by `b` and uses the range `x ∈ (b, ∞)`,
  so `b > 0` is implicit. `main` quantifies over all `b > 0`.
* The density is `f : ℝ → ℝ`; only its values on `[0, ∞)` matter. `Feasible` asks for
  `f t ≥ 0` for `t ≥ 0` and `∫_{(0, ∞)} f = 1`. No separate measurability hypothesis is added:
  the Bochner integral of a non-integrable function is `0 ≠ 1`, so `∫_{(0, ∞)} f = 1` already
  forces `f` to be integrable (hence a.e. measurable) on `(0, ∞)`. Consequently every integral in
  the constraints is the integral of an integrable function, and no junk value `0` for a
  non-integrable integrand can occur.
* `∫ t in (0 : ℝ)..x, g t` is the interval integral (equal to the integral over `(0, x]` for
  `x > 0`); `∫ t in Set.Ioi x, g t` is `∫_x^∞ g(t) dt`. All integrals are with respect to the
  Lebesgue measure.
* First constraint at `x = 0`: the expression `(b / x) * ∫_0^x f(t) dt` is `0 / 0` there, so
  the constraint can only be meant for `x > 0`, and `Feasible` imposes it for every `x > 0`.
  Both natural completions of this removable singularity leave the feasible set unchanged:
  Lean's value `b / 0 = 0` would read `1 ≤ C`, which follows from the constraints at `x > 0`
  (the integral there is nonnegative), and a limit value at `0+`, when it exists, is `≤ C`
  because every value at `x > 0` is.
* The second constraint is imposed exactly on `x ∈ (b, ∞)`, i.e. `b < x`. The division is by
  `b > 0`, so there is no junk value.
* The value of `C` is a free real variable: the set of attainable values is
  `{C | ∃ f, Feasible b f C}`.
-/

open MeasureTheory

namespace OMA.S_mo_446329

/-- `Feasible b f C` says that `(f, C)` is admissible for the program with parameter `b`:
`f` is nonnegative on `[0, ∞)`, has total mass `1` on `(0, ∞)`, and satisfies both families of
constraints with the bound `C`. The first constraint is imposed for `x > 0` (it is `0 / 0` at
`x = 0`), the second for `x > b`. -/
def Feasible (b : ℝ) (f : ℝ → ℝ) (C : ℝ) : Prop :=
  (∀ t : ℝ, 0 ≤ t → 0 ≤ f t) ∧
  (∫ t in Set.Ioi (0 : ℝ), f t) = 1 ∧
  (∀ x : ℝ, 0 < x → 1 + b / x * (∫ t in (0 : ℝ)..x, f t) ≤ C) ∧
  (∀ x : ℝ, b < x →
    1 / b * ((∫ t in (0 : ℝ)..x, (t + b) * f t) + x * (∫ t in Set.Ioi x, f t)) ≤ C)

/-- The uniform probability density on `[0, √2 * b]`, extended by `0` to the rest of `ℝ`. -/
noncomputable def optDensity (b : ℝ) : ℝ → ℝ :=
  Set.indicator (Set.Icc 0 (Real.sqrt 2 * b)) (fun _ => 1 / (Real.sqrt 2 * b))

theorem main : ∀ b : ℝ, 0 < b →
    IsLeast {C : ℝ | ∃ f : ℝ → ℝ, Feasible b f C} (1 + Real.sqrt 2 / 2) ∧
      Feasible b (optDensity b) (1 + Real.sqrt 2 / 2) := by
  sorry

end OMA.S_mo_446329
