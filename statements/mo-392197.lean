import Mathlib

/-!
# Lavrentiev phenomenon between $C^1$ and $C^2$

Source: https://mathoverflow.net/questions/392197 (Florian Gruen, 7 May 2021)
Credit: @sobrien032

Question (MathOverflow 392197, Florian Gruen, 7 May 2021).
"Does there exist a (onedimensional) functional that exhibits the Lavrentiev phenomenon between
$C^1$ and $C^2$ that is
$$ F(y) = \int_a^b f(t, y(t), y'(t))\,dt \quad\text{or possibly}\quad
   F(y) = \int_a^b f(t, y(t), y'(t), y''(t))\,dt $$
such that
$$ \inf_{y \in C^1([a,b])} F(y) < \inf_{y \in C^2([a,b])} F(y)\;? $$"
The question also notes: "Having no restrictions of $f$ could maybe give some possibility to
construct an example, using some kind of function like $y(t) = t^{5/3}$…?"

`main` states the affirmative answer for the primary first-order integral functional
`F(y) = ∫_a^b f(t, y(t), y'(t)) dt`.

Conventions and choices:
* The interval `[a, b]` is required to be nondegenerate (`a < b`).
* The function classes `C¹([a, b])` and `C²([a, b])` are modeled by `ContDiffOn ℝ 1 y (Set.Icc a b)`
  and `ContDiffOn ℝ 2 y (Set.Icc a b)` with no fixed endpoint constraints, matching the unrestricted
  infima in the question. The derivative `y'(t)` is `derivWithin y (Set.Icc a b) t`, which agrees
  with the ordinary derivative on `(a, b)` and gives the one-sided derivatives at `a` and `b`.
* In accordance with the question's explicit remark "Having no restrictions of $f$", `f` is any
  real-valued function `ℝ → ℝ → ℝ → ℝ` (not assumed continuous) such that the extended Lebesgue
  integral `F(y) = ∫_a^b f(t, y(t), y'(t)) dt ∈ [-∞, +∞]` is well-defined for every
  `y ∈ C¹([a, b])` (encoded by `HasExtIntegral`: `t ↦ f t (y t) (y'(t))` is a.e. strongly
  measurable on `[a, b]` and not both its positive and negative parts have infinite Lebesgue
  integral). Allowing extended values in `EReal` is standard in the calculus of variations (and
  covers both finite-energy functionals and nonnegative functionals taking `+∞`, such as the
  Cantor-graph example in Nate River's MathOverflow answer https://mathoverflow.net/a/398127);
  using `sInf` in `EReal` also avoids junk values when an energy set is unbounded below.
* What was not stated: the question offers the second-order form
  `∫_a^b f(t, y(t), y'(t), y''(t)) dt` only as an optional fallback ("or possibly"), and `y''` is
  not defined for general `y ∈ C¹([a, b])`. The remark suggesting `y(t) = t^{5/3}` is informal
  speculation rather than part of the claim.
-/

namespace OMA.S_mo_392197

open MeasureTheory

/-- A real-valued function `g` has a well-defined extended Lebesgue integral on `[a, b]` when it is
a.e. strongly measurable on `[a, b]` and at least one of its positive or negative parts has finite
Lebesgue integral on `[a, b]` (avoiding the indeterminate form `∞ - ∞`). -/
def HasExtIntegral (a b : ℝ) (g : ℝ → ℝ) : Prop :=
  AEStronglyMeasurable g (volume.restrict (Set.Icc a b)) ∧
    ((∫⁻ t in Set.Icc a b, ENNReal.ofReal (g t)) ≠ ⊤ ∨
      (∫⁻ t in Set.Icc a b, ENNReal.ofReal (-g t)) ≠ ⊤)

/-- The extended Lebesgue integral of `g` on `[a, b]` in `EReal = [-∞, +∞]`.
When `HasExtIntegral a b g` holds, this is the standard extended Lebesgue integral `∫ g⁺ - ∫ g⁻`,
and agrees with the Bochner integral whenever `g` is integrable on `[a, b]`. -/
noncomputable def extIntegral (a b : ℝ) (g : ℝ → ℝ) : EReal :=
  ((∫⁻ t in Set.Icc a b, ENNReal.ofReal (g t)) : EReal) -
    ((∫⁻ t in Set.Icc a b, ENNReal.ofReal (-g t)) : EReal)

/-- The first-order integral functional `F(y) = ∫_a^b f(t, y(t), y'(t)) dt` on `[a, b]`. -/
noncomputable def functional (a b : ℝ) (f : ℝ → ℝ → ℝ → ℝ) (y : ℝ → ℝ) : EReal :=
  extIntegral a b (fun t => f t (y t) (derivWithin y (Set.Icc a b) t))

/-- There exists a nondegenerate closed interval `[a, b]` and a real-valued integrand `f` whose
first-order integral functional is well-defined on `C¹([a, b])` and satisfies
`inf_{y ∈ C¹([a, b])} F(y) < inf_{y ∈ C²([a, b])} F(y)`. -/
theorem main :
    ∃ (a b : ℝ) (f : ℝ → ℝ → ℝ → ℝ), a < b ∧
      (∀ y : ℝ → ℝ, ContDiffOn ℝ 1 y (Set.Icc a b) →
        HasExtIntegral a b (fun t => f t (y t) (derivWithin y (Set.Icc a b) t))) ∧
      sInf { v : EReal | ∃ y : ℝ → ℝ, ContDiffOn ℝ 1 y (Set.Icc a b) ∧
        v = functional a b f y } <
      sInf { v : EReal | ∃ y : ℝ → ℝ, ContDiffOn ℝ 2 y (Set.Icc a b) ∧
        v = functional a b f y } := by
  sorry

end OMA.S_mo_392197
