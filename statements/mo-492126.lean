import Mathlib

/-!
# Preimages of Markov Operators with Prescribed L¹ Norm

Source: https://mathoverflow.net/questions/492126
Answer: https://mathoverflow.net/a/492408
Problem on MathOverflow (CC BY-SA 4.0).

Let `(X, ν)` and `(Y, μ)` be probability spaces. A linear operator
`T : L¹(X, ν) → L¹(Y, μ)` is called a Markov operator if it is positive
(`0 ≤ f → 0 ≤ T f`), sends the constant function `1` to `1`, and preserves
integrals (`∫ y, T f y ∂μ = ∫ x, f x ∂ν`). Let `U` and `V` be the open unit
balls in `L¹(X, ν)` and `L¹(Y, μ)`, respectively.

We formalize both parts of the answer to MathOverflow 492126:
1. Necessary and sufficient condition: a Markov operator `T` has exact
   norm-preserving preimages (`∀ f ∈ L¹(Y, μ), ∃ g ∈ L¹(X, ν), T g = f ∧ ‖g‖ = ‖f‖`)
   if and only if every nonnegative function in `L¹(Y, μ)` has a nonnegative
   preimage in `L¹(X, ν)`.
2. Counterexample (Narutaka Ozawa): there exist probability spaces `(X, ν)` and
   `(Y, μ)` and a Markov operator `T : L¹(X, ν) → L¹(Y, μ)` satisfying
   `T '' U = V` that fails to have exact norm-preserving preimages.
-/

open MeasureTheory

namespace OMA.S_mo_492126

/-- The constant function `1` as an element of `L¹(X, ν)` on a probability space. -/
noncomputable def oneLp {X : Type} [MeasurableSpace X] (ν : Measure X) [IsProbabilityMeasure ν] :
    Lp ℝ 1 ν :=
  (memLp_const (1 : ℝ)).toLp (fun _ => (1 : ℝ))

/-- A linear operator `T : L¹(X, ν) →ₗ[ℝ] L¹(Y, μ)` between probability spaces is a Markov operator
if it is positive, sends `1` to `1`, and preserves integrals. -/
def IsMarkovOperator {X Y : Type} [MeasurableSpace X] [MeasurableSpace Y]
    (ν : Measure X) (μ : Measure Y) [IsProbabilityMeasure ν] [IsProbabilityMeasure μ]
    (T : Lp ℝ 1 ν →ₗ[ℝ] Lp ℝ 1 μ) : Prop :=
  (∀ f : Lp ℝ 1 ν, 0 ≤ f → 0 ≤ T f) ∧
  T (oneLp ν) = oneLp μ ∧
  (∀ f : Lp ℝ 1 ν, ∫ y, T f y ∂μ = ∫ x, f x ∂ν)

theorem main :
    (∀ (X Y : Type) [MeasurableSpace X] [MeasurableSpace Y]
        (ν : Measure X) (μ : Measure Y) [IsProbabilityMeasure ν] [IsProbabilityMeasure μ]
        (T : Lp ℝ 1 ν →ₗ[ℝ] Lp ℝ 1 μ),
      IsMarkovOperator ν μ T →
        ((∀ f : Lp ℝ 1 μ, ∃ g : Lp ℝ 1 ν, T g = f ∧ ‖g‖ = ‖f‖) ↔
          (∀ f : Lp ℝ 1 μ, 0 ≤ f → ∃ g : Lp ℝ 1 ν, 0 ≤ g ∧ T g = f))) ∧
    (∃ (X Y : Type) (_ : MeasurableSpace X) (_ : MeasurableSpace Y)
        (ν : Measure X) (μ : Measure Y) (_ : IsProbabilityMeasure ν) (_ : IsProbabilityMeasure μ)
        (T : Lp ℝ 1 ν →ₗ[ℝ] Lp ℝ 1 μ),
      IsMarkovOperator ν μ T ∧
      T '' Metric.ball (0 : Lp ℝ 1 ν) 1 = Metric.ball (0 : Lp ℝ 1 μ) 1 ∧
      ¬ (∀ f : Lp ℝ 1 μ, ∃ g : Lp ℝ 1 ν, T g = f ∧ ‖g‖ = ‖f‖)) := by
  sorry

end OMA.S_mo_492126
