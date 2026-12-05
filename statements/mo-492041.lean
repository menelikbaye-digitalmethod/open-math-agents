import Mathlib

/-!
# Unit ball and Markov operator

Source: https://mathoverflow.net/questions/492041 (thibault_student, 4 May 2025).
Credit: @Andyi955

Let `ν` and `μ` be probability measures on measurable spaces `(X, A)` and `(Y, B)`,
respectively. A linear operator `T : L¹(X, ν) → L¹(Y, μ)` is called a Markov operator if:

1. `T` is positive: `0 ≤ f → 0 ≤ T f` (almost everywhere),
2. `T 1_X = 1_Y`,
3. `T` preserves integrals: `∫ y, T f y ∂μ = ∫ x, f x ∂ν` for all `f ∈ L¹(X, ν)`.

If `T(U) = V`, where `U` and `V` are the open unit balls in `L¹(X, ν)` and `L¹(Y, μ)`,
must we also have `T(closure U) = closure V`?

## Encoding

* `L¹(X, ν)` and `L¹(Y, μ)` are formalized as Mathlib's real Banach spaces `Lp ℝ 1 ν` and
  `Lp ℝ 1 μ`.
* Every positive integral-preserving linear operator `L¹(X, ν) →ₗ[ℝ] L¹(Y, μ)` is automatically
  a contraction (`‖T f‖ ≤ ‖f‖`) and hence continuous, so `T` is typed as a continuous linear
  operator `Lp ℝ 1 ν →L[ℝ] Lp ℝ 1 μ`.
* Positivity `0 ≤ f` uses the standard almost-everywhere partial order on `Lp ℝ 1`.
* The constant function `1` in `L¹` is `Lp.const 1 ν (1 : ℝ)`.
* The open unit balls `U` and `V` are `Metric.ball (0 : Lp ℝ 1 ν) 1` and
  `Metric.ball (0 : Lp ℝ 1 μ) 1`, and their closures are `closure (Metric.ball 0 1)`.
-/

namespace OMA.S_mo_492041

open MeasureTheory

/-- A continuous linear operator `T : L¹(X, ν) →L[ℝ] L¹(Y, μ)` between real `L¹` spaces of
probability spaces is a Markov operator if it is positive, maps the constant `1` function to
`1`, and preserves integrals. -/
def IsMarkovOperator {X Y : Type*} [MeasurableSpace X] [MeasurableSpace Y]
    {ν : Measure X} {μ : Measure Y} [IsProbabilityMeasure ν] [IsProbabilityMeasure μ]
    (T : Lp ℝ 1 ν →L[ℝ] Lp ℝ 1 μ) : Prop :=
  (∀ f : Lp ℝ 1 ν, 0 ≤ f → 0 ≤ T f) ∧
  T (Lp.const 1 ν (1 : ℝ)) = Lp.const 1 μ (1 : ℝ) ∧
  (∀ f : Lp ℝ 1 ν, ∫ y, T f y ∂μ = ∫ x, f x ∂ν)

/-- **MathOverflow #492041**: If `T : L¹(X, ν) → L¹(Y, μ)` is a Markov operator between
probability spaces mapping the open unit ball onto the open unit ball, does `T` necessarily
map the closed unit ball onto the closed unit ball? -/
theorem main :
    ∀ (X Y : Type) [MeasurableSpace X] [MeasurableSpace Y]
      (ν : Measure X) (μ : Measure Y) [IsProbabilityMeasure ν] [IsProbabilityMeasure μ]
      (T : Lp ℝ 1 ν →L[ℝ] Lp ℝ 1 μ),
      IsMarkovOperator T →
      T '' Metric.ball (0 : Lp ℝ 1 ν) 1 = Metric.ball (0 : Lp ℝ 1 μ) 1 →
      T '' closure (Metric.ball (0 : Lp ℝ 1 ν) 1) = closure (Metric.ball (0 : Lp ℝ 1 μ) 1) := by
  sorry

end OMA.S_mo_492041
