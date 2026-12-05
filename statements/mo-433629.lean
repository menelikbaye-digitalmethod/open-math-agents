import Mathlib.Probability.CDF
import Mathlib.Probability.Kernel.MeasurableLIntegral
import Mathlib.MeasureTheory.Constructions.Pi
import Mathlib.MeasureTheory.Integral.Bochner.Basic
import Mathlib.Analysis.SpecialFunctions.Exp

/-!
# Hoeffding concentration for the average of random measures on the line

Question by Tyler6, MathOverflow 433629, October 2022.
https://mathoverflow.net/questions/433629/concentration-inequalities-for-random-measures

The source asks whether the displayed two-sided Hoeffding bound extends to
the Wasserstein distance from the average measure to its common mean. This
formalization uses the first Wasserstein distance and the independence
assumption of the scalar Hoeffding inequality cited in the question.
Neither the order of the distance nor independence is explicit in the post.

A Markov kernel assigns a random probability measure to each outcome.
Drawing the marginal outcomes independently gives the product law. The
mean of each random measure is the marginal law bound to its kernel.
The marginal laws and the kernels may differ across observations.
-/
namespace OMA.S_mo_433629
open MeasureTheory ProbabilityTheory Set
open scoped ENNReal BigOperators

/-- Kantorovich–Rubinstein dual formula on the real line. -/
noncomputable def w1 (μ ν : Measure ℝ) : ℝ :=
  sSup {z : ℝ | ∃ φ : ℝ → ℝ, LipschitzWith 1 φ ∧
    z = |(∫ x, φ x ∂μ) - ∫ x, φ x ∂ν|}

/-- Average of the observed probability measures. -/
noncomputable def empirical {Ω : Type*} [MeasurableSpace Ω] {n : ℕ}
    (κ : Fin n → Kernel Ω ℝ) (w : Fin n → Ω) : Measure ℝ :=
  (n : ℝ≥0∞)⁻¹ • ∑ i, κ i (w i)

theorem main :
    ∀ (Ω : Type*) [MeasurableSpace Ω] (n : ℕ) (p : Fin n → Measure Ω)
      [∀ i, IsProbabilityMeasure (p i)] (κ : Fin n → Kernel Ω ℝ)
      [∀ i, IsMarkovKernel (κ i)] (ν : Measure ℝ) [IsProbabilityMeasure ν]
      (a b t : ℝ), 0 < n → a < b → 0 ≤ t →
      (∀ i, (p i).bind (κ i) = ν) →
      (∀ i, ∀ᵐ z ∂p i, ∀ᵐ x ∂κ i z, x ∈ Icc a b) →
      (Measure.pi p).real {w | t ≤ w1 ν (empirical κ w)} ≤
        2 * Real.exp (-2 * n * t^2 / (b-a)^2) := by
  sorry

end OMA.S_mo_433629
