import Mathlib

/-!
# Question about Skorokhod representation of random variables

Source: https://mathoverflow.net/questions/227770
Credit: @xor2k

The question (MathOverflow 227770) reads:
  It is known that for any two probability measures mu and nu on R that are close in the
  Prokhorov metric rho, i.e. rho(mu,nu) < epsilon, then there exist two random variables X and Y
  defined on some probability space s.t. Law(X)=mu, Law(Y)=nu and P[|X-Y| > epsilon] < epsilon.
  My question is the following: If the mu and nu above satisfy
    | int_R (x-K)^+ dmu(x) - int_R (x-K)^+ dnu(x) | < epsilon for all K in R.
  Could we find some couple of random variables X and Y s.t. Law(X)=mu, Law(Y)=nu and
    E[|X-Y|] < f(epsilon),
  where f: R_+ -> R_+ is some continuous function with f(0)=0.

What is stated: `main` is the positive answer, read with one function `f` for all `ε`, `μ`,
`ν`: there is a continuous `f : ℝ≥0 → ℝ≥0` with `f 0 = 0` such that for every `ε > 0` and all
probability measures `μ`, `ν` on `ℝ` satisfying the displayed condition for all `K` there is a
coupling `γ` of `μ` and `ν` with `E|X - Y| < f ε`. (If `f` were allowed to depend on `μ` and
`ν`, the question would be trivial.) The first paragraph (the Prokhorov case) is known to the
asker and is not stated.

Reading choices:
* A pair of random variables `X`, `Y` on some probability space with laws `μ`, `ν` is the same
  as its joint law: a probability measure `γ` on `ℝ × ℝ` with marginals `μ` and `ν`; then
  `E|X - Y|` is the integral of `|x - y|` against `γ`. It is taken as an extended nonnegative
  real (`lintegral`), so a coupling with infinite expectation does not satisfy `< f ε`.
* The displayed condition presupposes that the two integrals exist; it is read as: for every
  real `K`, `(x - K)^+` is integrable for `μ` and for `ν`, and the two integrals differ by less
  than `ε` in absolute value.
* `ε` ranges over the positive reals (for `ε = 0` the condition can never hold).
-/

namespace OMA.S_mo_227770

open MeasureTheory

/-- The displayed condition of the question: the integrals of `(x - K)^+` against `μ` and
against `ν` exist and differ by less than `ε`, for every real `K`. -/
def CallClose (ε : ℝ) (μ ν : Measure ℝ) : Prop :=
  ∀ K : ℝ, Integrable (fun x => max (x - K) 0) μ ∧ Integrable (fun x => max (x - K) 0) ν ∧
    |(∫ x, max (x - K) 0 ∂μ) - ∫ x, max (x - K) 0 ∂ν| < ε

/-- `γ` is the joint law of a pair of random variables with laws `μ` and `ν`. -/
def IsCoupling (μ ν : Measure ℝ) (γ : Measure (ℝ × ℝ)) : Prop :=
  IsProbabilityMeasure γ ∧ γ.map Prod.fst = μ ∧ γ.map Prod.snd = ν

/-- The positive answer to the question. -/
theorem main : ∃ f : NNReal → NNReal, Continuous f ∧ f 0 = 0 ∧
    ∀ ε : NNReal, 0 < ε → ∀ μ ν : Measure ℝ, IsProbabilityMeasure μ → IsProbabilityMeasure ν →
      CallClose (ε : ℝ) μ ν →
      ∃ γ : Measure (ℝ × ℝ), IsCoupling μ ν γ ∧
        ∫⁻ p, ENNReal.ofReal |p.1 - p.2| ∂γ < (f ε : ENNReal) := by
  sorry

end OMA.S_mo_227770
