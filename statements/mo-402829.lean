import Mathlib.Analysis.Normed.Lp.lpSpace
import Mathlib.MeasureTheory.Function.ConvergenceInDistribution
import Mathlib.Probability.Distributions.Gaussian.Real
import Mathlib.Probability.Independence.Basic

/-!
# Donsker class and law of the iterated logarithm

Source: https://mathoverflow.net/questions/402829

A countable index type labels the measurable functions in the class. Each function has
an expectation under the common law `P` of the independent observations `X`.
Uniform tightness means that a compact subset of the space of bounded real families,
with the supremum norm, captures the normalized empirical processes uniformly in the
sample size. The compact-set event is expressed in terms of the coordinates of the
process. Convergence of the finite-dimensional laws to a centered Gaussian process
is expressed by the equivalent convergence of all finite real linear combinations.
The iterated-logarithm bound starts at sample size 3, where its denominator is positive.
-/

open MeasureTheory ProbabilityTheory Filter
open scoped ENNReal NNReal

namespace OMA.S_mo_402829

noncomputable section

/-- The centered empirical sum in a single coordinate. -/
def empiricalSum {E Ω I : Type*} [MeasurableSpace E]
    (P : Measure E) (f : I → E → ℝ) (X : ℕ → Ω → E)
    (n : ℕ) (ω : Ω) (i : I) : ℝ :=
  ∑ j ∈ Finset.range n, (f i (X j ω) - ∫ x, f i x ∂P)

/-- Uniform tightness for the supremum norm and convergence of finite-dimensional laws. -/
def IsDonsker {Ω I : Type*} [MeasurableSpace Ω] (μ : Measure Ω) [IsProbabilityMeasure μ]
    (S : ℕ → Ω → I → ℝ) : Prop :=
  (∀ ε : ℝ≥0∞, 0 < ε → ∃ K : Set (lp (fun _ : I ↦ ℝ) ∞), IsCompact K ∧
    ∀ n : ℕ, 1 ≤ n →
      μ {ω | ¬ ∃ g ∈ K, ∀ i, g i = (Real.sqrt n)⁻¹ * S n ω i} < ε) ∧
  (∃ ν : Measure (I → ℝ), IsProbabilityMeasure ν ∧
    ∀ (s : Finset I) (a : I → ℝ), ∃ v : ℝ≥0,
      HasLaw (fun g : I → ℝ ↦ ∑ i ∈ s, a i * g i) (gaussianReal 0 v) ν ∧
      TendstoInDistribution
        (fun n : ℕ ↦ fun ω ↦ ∑ i ∈ s, a i * ((Real.sqrt n)⁻¹ * S n ω i))
        atTop id (fun _ ↦ μ) (gaussianReal 0 v))

/-- Does the Donsker property force an almost-sure uniform iterated-logarithm bound? -/
theorem main :
    ∀ {E Ω I : Type} [MeasurableSpace E] [MeasurableSpace Ω] [Countable I]
      (P : Measure E) (μ : Measure Ω) [IsProbabilityMeasure P] [IsProbabilityMeasure μ]
      (f : I → E → ℝ) (X : ℕ → Ω → E),
      (∀ i, Integrable (f i) P) → iIndepFun X μ → (∀ j, HasLaw (X j) P μ) →
      IsDonsker μ (empiricalSum P f X) →
      ∀ᵐ ω ∂μ, ∃ C : ℝ, ∀ n : ℕ, 3 ≤ n → ∀ i,
        |empiricalSum P f X n ω i| / Real.sqrt (2 * n * Real.log (Real.log n)) ≤ C := by
  sorry

end

end OMA.S_mo_402829
