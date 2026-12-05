import Mathlib

/-!
# How to check if a symmetric random variable is the difference of two iid symmetric random variables

Source: https://mathoverflow.net/questions/179040
Credit: @xor2k

The question (MathOverflow 179040) reads:
  I have the continuous symmetric random variable X in R. If I know its distribution function
  F(x) what are the conditions on F(x) so that X=Y_1 - Y_2 where Y_i are also iid continuous
  symmetric random variables in R.

What is stated: the question asks for conditions; the only answer on the page (score 1) says
that no conditions are necessary. `main` states that claim: every continuous symmetric law on R
is the law of Y_1 - Y_2 for Y_1, Y_2 iid with a continuous symmetric law. (The answer argues with
Y_1 = X + Y_2, which does not give identically distributed Y_1, Y_2.)

Conventions:
* A random variable is represented by its law, a measure on R; X = Y_1 - Y_2 is read as an
  equality of laws (the law of X is the image of the product law of (Y_1, Y_2) under
  (y_1, y_2) to y_1 - y_2); independence of Y_1, Y_2 with common law nu means that their joint
  law is the product measure nu x nu.
* Continuous: the distribution function is continuous, that is, every single point has measure
  zero (`NullSingletonClass`).
* Symmetric: the law is invariant under x to -x.
-/

namespace OMA.S_mo_179040

open MeasureTheory

/-- The law of a continuous symmetric real random variable: a probability measure without atoms
that is invariant under `x ↦ -x`. -/
def IsContinuousSymmetric (μ : Measure ℝ) : Prop :=
  IsProbabilityMeasure μ ∧ NullSingletonClass μ ∧ μ.map (fun x => -x) = μ

/-- Every continuous symmetric law is the law of `Y₁ - Y₂` with `Y₁, Y₂` iid continuous
symmetric. -/
theorem main : ∀ μ : Measure ℝ, IsContinuousSymmetric μ →
    ∃ ν : Measure ℝ, IsContinuousSymmetric ν ∧ (ν.prod ν).map (fun p => p.1 - p.2) = μ := by
  sorry

end OMA.S_mo_179040
