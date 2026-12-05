import Mathlib

/-!
# Capacity of the Bernoulli-parameter channel under a mean constraint

Source: https://mathoverflow.net/questions/122983
Formalization: AI-generated with claude-code (claude-opus-5-5), submitted by @FarzanAhmedHossain

The question (quoted from the source):

> Given a conditional distribution `P_{Y|X}` I'd like to find the prior distribution `P_X` that
> maximizes the mutual information `I(X;Y)` with `P_Y(y) = ∫ P_{Y|X}(y|x) P_X(x) dx` (this
> corresponds to finding the channel capacity `C(X;Y) := max_{P_X} I(X;Y)`) subject to the
> constraint `E_{P_X}[-log(X)] = a`.
>
> In my particular case, `P_{Y|X}` is a Bernoulli distribution with `X` as its parameter and I'm
> looking for a distribution over the parameter.
>
> My intuition would tell me this should be some Beta-distribution (something like
> `Beta(1/a, 1)`?!) in my particular case [...]

In the comments the asker clarifies `P(Y = 1 | X = x) = x`, `X ∈ [0, 1]`, and adds:
"If the constraint is the problem, `E[X] = a` would also be ok."

Reading choices (for the reviewer):

* The constraint used is the asker's accepted fallback `E[X] = a`. The original constraint
  `E[-log X] = a` is set aside (the asker explicitly allows the replacement).
* The channel: `X ∈ [0, 1]`, `Y | X = x ~ Bernoulli(x)`. The input law is an arbitrary Borel
  probability measure `μ` on `ℝ` with `μ ([0,1]ᶜ) = 0`.
* The output law is `Bernoulli(m)` with `m = ∫ x dμ`. Mutual information is defined in the
  standard way as `E_X[KL(P_{Y|X} ‖ P_Y)]`, i.e.
  `I(μ) = ∫ (x log (x/m) + (1-x) log ((1-x)/(1-m))) dμ(x)`, in nats (natural log). Mathlib's
  convention `log 0 = 0` (and `t / 0 = 0`) gives the usual `0 log 0 = 0` convention; the
  integrand is bounded on `[0,1]`, so the Bochner integral is the genuine integral.
* The capacity is the supremum over admissible laws; the claim `main` states that the set of
  achievable mutual informations has a greatest element (so the supremum is attained), and
  identifies it as the binary entropy `h(a) = Real.binEntropy a`, for every `a ∈ [0,1]`.
  (This answers the question; it is not the Beta law the asker guessed.)
-/

namespace OMA.S_mo_122983

open MeasureTheory

/-- The mean `E[X] = ∫ x dμ` of the input law. -/
noncomputable def mean (μ : Measure ℝ) : ℝ := ∫ x, x ∂μ

/-- `KL(Bernoulli(x) ‖ Bernoulli(m))` in nats, with Mathlib's `log 0 = 0` convention. -/
noncomputable def klBern (x m : ℝ) : ℝ :=
  x * Real.log (x / m) + (1 - x) * Real.log ((1 - x) / (1 - m))

/-- Mutual information `I(X;Y) = E_X[KL(P_{Y|X} ‖ P_Y)]` of the channel `Y | X = x ~ Bernoulli(x)`
with input law `μ`; the output law is `Bernoulli(mean μ)`. -/
noncomputable def mutualInfo (μ : Measure ℝ) : ℝ := ∫ x, klBern x (mean μ) ∂μ

/-- Admissible input laws: probability measures on `ℝ` concentrated on `[0,1]` with `E[X] = a`. -/
def Admissible (a : ℝ) (μ : Measure ℝ) : Prop :=
  IsProbabilityMeasure μ ∧ μ (Set.Icc (0 : ℝ) 1)ᶜ = 0 ∧ mean μ = a

/-- For every `a ∈ [0,1]`, the capacity of the channel `Y | X = x ~ Bernoulli(x)` under the
constraint `E[X] = a` is attained and equals the binary entropy `h(a)` (in nats). -/
theorem main :
    ∀ a ∈ Set.Icc (0 : ℝ) 1,
      IsGreatest {I : ℝ | ∃ μ : Measure ℝ, Admissible a μ ∧ mutualInfo μ = I}
        (Real.binEntropy a) := by
  sorry

end OMA.S_mo_122983
