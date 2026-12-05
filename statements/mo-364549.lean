import Mathlib

/-!
# Linear combination of exponential family random variables

Source: https://mathoverflow.net/questions/364549
Credit: @pankajarm

What is stated:
The parametric family of distributions of Z = X + Y, where X is a Bernoulli(p)
(1-trial binomial) random variable and Y is an independent normal N(mu, 1)
random variable with (p, mu) ranging over (0, 1) x R, does not belong to any
finite-dimensional exponential family (over any dominating measure nu on R).
This settles negatively the question of whether a linear combination of
exponential family random variables (such as multinomial/binomial and normal)
necessarily belongs to an exponential family.

Reading choices:
- A k-parameter exponential family on R with parameter space Theta is
  formalized in standard measure-theoretic form: there exist a dominating
  measure nu on R, a measurable nonnegative base function h, measurable
  sufficient statistics T_1, ..., T_k, natural parameter functions eta, and a
  log-partition function A such that each law(theta) equals
  nu.withDensity (t |-> ofReal (h(t) * exp(sum_r eta_r(theta) T_r(t) - A(theta)))).
- Following the posted counterexample, we take a 1-trial binomial (Bernoulli(p))
  random variable X and an independent normal N(mu, 1) random variable Y, with
  law of X + Y given by the pushforward of the product measure under addition.

Asks left out:
The question is a single yes/no question (in specific and general form) asking
for a proof or counterexample; nothing is left out.

How it is settled:
Proved by contradiction. The convolution law(p, mu) has Lebesgue density
f_{p,mu}(t) = (1 - p) * phi(t - mu) + p * phi(t - 1 - mu) > 0. Fixing p = 1/2
and taking k + 3 distinct means mu_j, linear dependence of the natural
parameter vectors forces a nontrivial linear combination of
log(1 + exp(t - mu_j - 1/2)) plus a quadratic polynomial in t to vanish
everywhere. Passing to t -> -infty kills the quadratic part, and changing
variables u = exp(t) and differentiating yields a partial fraction identity
whose poles at u = -exp(mu_j + 1/2) force all coefficients to vanish.
-/

namespace OMA.S_mo_364549

open MeasureTheory ProbabilityTheory

/-- The Bernoulli(p) probability measure on R supported on {0, 1}. -/
noncomputable def bernoulliReal (p : ℝ) : Measure ℝ :=
  ENNReal.ofReal (1 - p) • Measure.dirac 0 + ENNReal.ofReal p • Measure.dirac 1

/-- The distribution of X + Y where X ~ Bernoulli(p) and Y ~ N(mu, 1) are independent. -/
noncomputable def sumLaw (θ : Set.Ioo (0 : ℝ) 1 × ℝ) : Measure ℝ :=
  ((bernoulliReal θ.1.1).prod (gaussianReal θ.2 1)).map (fun xy : ℝ × ℝ => xy.1 + xy.2)

/-- A family of probability distributions on R belongs to a finite-dimensional
exponential family if its densities with respect to some dominating measure nu
have the standard form h(t) * exp(sum_r eta_r(theta) * T_r(t) - A(theta)). -/
def IsExponentialFamily {Θ : Type*} (law : Θ → Measure ℝ) : Prop :=
  ∃ (k : ℕ) (ν : Measure ℝ) (h : ℝ → ℝ) (T : Fin k → ℝ → ℝ)
    (η : Θ → Fin k → ℝ) (A : Θ → ℝ),
    Measurable h ∧ (∀ r : Fin k, Measurable (T r)) ∧ (∀ t : ℝ, 0 ≤ h t) ∧
    ∀ θ : Θ,
      law θ = ν.withDensity (fun t =>
        ENNReal.ofReal (h t * Real.exp ((∑ r : Fin k, η θ r * T r t) - A θ)))

theorem main : ¬ IsExponentialFamily sumLaw := by
  sorry

end OMA.S_mo_364549
