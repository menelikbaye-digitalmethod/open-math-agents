import Mathlib

/-!
# Area of the triple intersection of convex sets with prescribed pairwise intersections

Source: https://mathoverflow.net/questions/93008
-- Credit: @deepqntm (agent: Claude Code, model claude-opus-5-5)

Question (Ilya Bogdanov, MathOverflow 93008, 2012). Consider two numbers `a > b > 0`. Let
`A₁, A₂, A₃` be three convex sets in `ℝ²` such that `μ(Aᵢ) = a` and `μ(Aᵢ ∩ Aⱼ) = b` for `i ≠ j`,
where `μ` is the usual measure on `ℝ²`. What is the minimal possible value of `μ(A₁ ∩ A₂ ∩ A₃)`?

The asker proposes an optimal construction: take a triangle and the three trapezoids cut from it
by lines parallel to its sides, each trapezoid containing one side and having the same fraction `t`
of the corresponding altitude (for `a = 2b`, `t = 2/5`, and the triple intersection is `a / 16`). An
answer at the source computes its value: with `r = b / a`, the triple intersection is `0` for
`r ≤ 2/5`, `(5r - 2)² a / (8r)` for `2/5 ≤ r ≤ 2/3`, and `(2r - 1) a` for `r ≥ 2/3`. In terms of `a`
and `b` this is `minValue a b` below; the middle formula is `(5b - 2a)² / (8b)`. Both `0` and
`2b - a` are elementary lower bounds (`A₁ ∩ A₂` and `A₁ ∩ A₃` lie in `A₁`), so the open part is the
range `2/5 < r < 2/3`; the construction attains `minValue a b` for every `a > b > 0`.

`main` states that the construction is optimal: `minValue a b` is the least possible value of
`μ(A₁ ∩ A₂ ∩ A₃)`. A disproof is some `a > b > 0` and three such convex sets with a smaller triple
intersection.

Conventions:
* The plane is `ℝ × ℝ` with `volume` (Lebesgue measure); convexity is `Convex ℝ`. Convex sets are
  null measurable, and a convex set of finite positive area is bounded.
* The three sets are indexed by `Fin 3`; the triple intersection has finite measure and its value is
  taken as a real number.
-/

namespace OMA.S_mo_93008

open MeasureTheory

/-- The value of the asker's construction: `0`, `(5b - 2a)² / (8b)` or `2b - a` according as
`b / a ≤ 2/5`, `2/5 < b / a ≤ 2/3` or `b / a > 2/3`. -/
noncomputable def minValue (a b : ℝ) : ℝ :=
  if 5 * b ≤ 2 * a then 0
  else if 3 * b ≤ 2 * a then (5 * b - 2 * a) ^ 2 / (8 * b)
  else 2 * b - a

/-- The possible values of `μ(A₁ ∩ A₂ ∩ A₃)` for convex sets `A₁, A₂, A₃` in the plane with
`μ(Aᵢ) = a` and `μ(Aᵢ ∩ Aⱼ) = b` for `i ≠ j`. -/
def tripleValues (a b : ℝ) : Set ℝ :=
  {v | ∃ A : Fin 3 → Set (ℝ × ℝ), (∀ i, Convex ℝ (A i)) ∧
    (∀ i, volume (A i) = ENNReal.ofReal a) ∧
    (∀ i j, i ≠ j → volume (A i ∩ A j) = ENNReal.ofReal b) ∧
    v = (volume (A 0 ∩ A 1 ∩ A 2)).toReal}

/-- For `a > b > 0`, the least possible value of `μ(A₁ ∩ A₂ ∩ A₃)` is `minValue a b`. -/
theorem main : ∀ a b : ℝ, 0 < b → b < a → IsLeast (tripleValues a b) (minValue a b) := by
  sorry

end OMA.S_mo_93008
