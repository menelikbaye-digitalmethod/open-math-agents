import Mathlib

/-!
# Construction of a random variable

Source: https://mathoverflow.net/questions/237367
Credit: @harryxo

The question asks how to obtain the pointwise identity
`Z(θₛ(ω, ξ)) = max (Z(ω, ξ) - s) 0` for the auxiliary mean-one exponential
clock on the product of the original probability space with `[0, ∞)`.

`main` asserts that the product space admits such a clock with the stated law
and independence. A disproof would show that some product extension with the
specified shift admits no clock satisfying these requirements.

Formalization notes

* `ℝ≥0` is the extra coordinate as well as the type of times and clock values.
  Subtraction in `ℝ≥0` is the positive part of real subtraction.
* `clockMeasure` is the unit-rate exponential measure on the nonnegative
  reals, obtained by mapping the real exponential measure to `ℝ≥0`.
* The first projection carries all information about the original process.
  Independence from it yields independence from the original process, whose
  coordinates are measurable functions of the first projection.
* The conclusion gives one clock simultaneously for all original probability
  measures, hence for every starting-state law in the question. The auxiliary
  identity uses only the given family of shifts on the original space.
-/

open MeasureTheory ProbabilityTheory
open scoped NNReal

namespace OMA.S_mo_237367

noncomputable def clockMeasure : Measure ℝ≥0 :=
  (expMeasure 1).map Real.toNNReal

theorem main : ∀ {Ω : Type*} [MeasurableSpace Ω] (θ : ℝ≥0 → Ω → Ω),
    ∃ Z : Ω × ℝ≥0 → ℝ≥0, Measurable Z ∧
      (∀ μ : Measure Ω, IsProbabilityMeasure μ →
        IndepFun Prod.fst Z (μ.prod clockMeasure) ∧
          ∀ a : ℝ≥0, (μ.prod clockMeasure) {p | a < Z p} =
            ENNReal.ofReal (Real.exp (-(a : ℝ)))) ∧
      ∀ (s : ℝ≥0) (ω : Ω) (ξ : ℝ≥0), Z (θ s ω, ξ - s) = Z (ω, ξ) - s := by
  sorry

end OMA.S_mo_237367
