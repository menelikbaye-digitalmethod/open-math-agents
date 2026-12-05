import Mathlib

/-!
# Several definitions of approximate continuity of real functions (Question 1)

Source: https://mathoverflow.net/questions/350468
Credit: @xor2k

The post starts from this definition:
'A function f : R -> R is approximately continuous at x_0 iff there exists a set A in L such
that x_0 in Phi(A) and lim_{x -> x_0, x in A} f(x) = f(x_0), where L is the set of all Lebesgue
measurable subsets in R, and Phi(A) is the set of all density points of A subset R.'
and asks:
'Question1: Can we write the above definition in epsilon-delta form as follows?
A function f : R -> R is approximately continuous at x_0 if and only if for each epsilon > 0
there exist delta > 0 and A in L with x_0 in Phi(A) such that |f(x) - f(x_0)| < epsilon
whenever x in (x_0 - delta, x_0 + delta) cap A'

Only Question 1 is stated here: for every f : R -> R and every point x_0 the two definitions
are equivalent. Question 2 of the post (density of the sets {y : |f(y) - f(x_0)| < epsilon})
is not covered.

Reading choices:
* Lebesgue measure is `MeasureTheory.volume` on `ℝ`. The Lebesgue measurable sets (the class L)
  are the null measurable sets for `volume` (`NullMeasurableSet A volume`), that is, the
  completion of the Borel sets.
* No measurability assumption on f (the post has none).
* x is a density point of A when volume (A ∩ [x - r, x + r]) / (2 r) tends to 1 as r tends to
  0 from the right (symmetric closed intervals, the usual definition on the line).
* The limit of f at x_0 along A is `Filter.Tendsto f (nhdsWithin x_0 A) (nhds (f x_0))`; whether
  x_0 itself is in A does not matter, since the value there is f x_0.
* The answer is read as yes: `main` is the equivalence for all f and x_0.

Disclosure: answer 350747 on the source page (not accepted) sketches a proof of this
equivalence; the dump of the page ends in April 2024 and later answers were not available.
-/

open MeasureTheory Set Filter Topology

namespace OMA.S_mo_350468

/-- `x` is a density point of `A`: the relative Lebesgue measure of `A` in `[x - r, x + r]`
tends to `1` as `r → 0⁺`. -/
def IsDensityPoint (A : Set ℝ) (x : ℝ) : Prop :=
  Tendsto (fun r : ℝ => (volume (A ∩ Icc (x - r) (x + r))).toReal / (2 * r)) (𝓝[>] 0) (𝓝 1)

/-- The definition of approximate continuity at `x₀` the post starts from. -/
def ApproxContAt (f : ℝ → ℝ) (x₀ : ℝ) : Prop :=
  ∃ A : Set ℝ, NullMeasurableSet A volume ∧ IsDensityPoint A x₀ ∧
    Tendsto f (𝓝[A] x₀) (𝓝 (f x₀))

/-- The epsilon-delta form proposed in Question 1. -/
def ApproxContAtEpsDelta (f : ℝ → ℝ) (x₀ : ℝ) : Prop :=
  ∀ ε : ℝ, 0 < ε → ∃ δ : ℝ, 0 < δ ∧ ∃ A : Set ℝ, NullMeasurableSet A volume ∧
    IsDensityPoint A x₀ ∧ ∀ x ∈ Ioo (x₀ - δ) (x₀ + δ) ∩ A, |f x - f x₀| < ε

/-- Question 1: the two definitions agree for every function and every point. -/
theorem main : ∀ (f : ℝ → ℝ) (x₀ : ℝ), ApproxContAt f x₀ ↔ ApproxContAtEpsDelta f x₀ := by
  sorry

end OMA.S_mo_350468
