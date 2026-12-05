import Mathlib

/-!
Source: https://mathoverflow.net/questions/318829
Credit: @joaonevess

The question asks “What is $\sum_{k=0}^{+\infty}{k⋅p(k;\mu_1,\mu_2)}$,
where $p$ is the pmf of Skellam distribution?” It defines the random
variable of interest as the positive part of the difference of two
independent Poisson variables.

The rates are positive, as in the probability mass formula in the
question. poissonMass is the singleton mass of Mathlib's Poisson
measure. For k ≥ 0, the Skellam probability is the sum of joint masses
at pairs (y+k,y), using independence. nonnegativeMass is the probability
that the difference is at least zero. besselI is the usual series for
the integer-order modified Bessel function of the first kind.

The score-zero answer gives the conditional moment and then multiplies
it by the probability of a nonnegative difference to obtain the
requested partial moment. The statement is that resulting identity,
with its normalization factor Z times exp of minus the sum of the
rates written as nonnegativeMass. The proof sums the Poisson mass
recurrence and expands the Bessel terms of orders zero and one.
-/

namespace OMA.S_mo_318829

open MeasureTheory ProbabilityTheory
open scoped NNReal

noncomputable def poissonMass (μ : ℝ≥0) (n : ℕ) : ℝ :=
  (poissonMeasure μ).real {n}

noncomputable def skellamMass (μ₁ μ₂ : ℝ≥0) (k : ℕ) : ℝ :=
  ∑' y : ℕ, poissonMass μ₁ (y + k) * poissonMass μ₂ y

noncomputable def nonnegativeMass (μ₁ μ₂ : ℝ≥0) : ℝ :=
  ∑' k : ℕ, skellamMass μ₁ μ₂ k

noncomputable def besselI (m : ℕ) (z : ℝ) : ℝ :=
  ∑' y : ℕ, (z / 2) ^ (2 * y + m) / ((y.factorial : ℝ) * ((y + m).factorial : ℝ))

theorem main : ∀ (μ₁ μ₂ : ℝ≥0), 0 < μ₁ → 0 < μ₂ →
    let r := Real.sqrt ((μ₁ : ℝ) * μ₂)
    (∑' k : ℕ, (k : ℝ) * skellamMass μ₁ μ₂ k) =
      ((μ₁ : ℝ) - (μ₂ : ℝ)) * nonnegativeMass μ₁ μ₂ +
        Real.exp (-((μ₁ : ℝ) + μ₂)) * ((μ₂ : ℝ) * besselI 0 (2 * r) + r * besselI 1 (2 * r)) := by
  sorry

end OMA.S_mo_318829
