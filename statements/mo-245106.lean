import Mathlib.Probability.Distributions.Geometric
import Mathlib.Probability.Kernel.Integral
import Mathlib.Analysis.SpecialFunctions.Pow.Real
import Mathlib.MeasureTheory.Constructions.BorelSpace.Basic

/-!
# Asymptotic growth of a Markov chain

https://mathoverflow.net/questions/245106

A discrete-time chain on the nonnegative Euclidean orthant has finite one-step
support, uniformly bounded steps, and positive radial drift that tends to zero
at infinity. The question is whether its expected radius grows sublinearly.
The initial probability law is arbitrary, as in the general question.
-/

open Filter MeasureTheory ProbabilityTheory
open scoped ENNReal NNReal Topology

namespace OMA.S_mo_245106

abbrev State (d : ℕ) := Fin d → ℝ≥0

noncomputable def radius {d : ℕ} (x : State d) : ℝ :=
  Real.sqrt (∑ i, (x i : ℝ) ^ 2)

noncomputable def stepDist {d : ℕ} (x y : State d) : ℝ :=
  Real.sqrt (∑ i, ((y i : ℝ) - (x i : ℝ)) ^ 2)

noncomputable def drift {d : ℕ} (K : Kernel (State d) (State d)) (x : State d) : ℝ :=
  ∫ y, radius y - radius x ∂K x

noncomputable def lawAt {d : ℕ} (K : Kernel (State d) (State d))
    (μ : Measure (State d)) : ℕ → Measure (State d)
  | 0 => μ
  | n + 1 => (lawAt K μ n).bind K

noncomputable def meanRadius {d : ℕ} (μ : Measure (State d)) : ℝ≥0∞ :=
  ∫⁻ x, ENNReal.ofReal (radius x) ∂μ

theorem main :
    ∀ (d : ℕ) (K : Kernel (State d) (State d)) (μ : Measure (State d)),
      IsMarkovKernel K → IsProbabilityMeasure μ →
      (∀ x, ∃ s : Finset (State d), K x (s : Set (State d)) = 1) →
      (∃ c : ℝ, ∀ n, ∀ᵐ x ∂lawAt K μ n, ∀ᵐ y ∂K x, stepDist x y ≤ c) →
      (∀ x, 0 < drift K x) →
      (∀ ε : ℝ, 0 < ε → ∃ R : ℝ, ∀ x, R ≤ radius x → drift K x ≤ ε) →
      Tendsto (fun n : ℕ ↦ meanRadius (lawAt K μ n) / (n : ℝ≥0∞)) atTop (𝓝 0) := by
  sorry

end OMA.S_mo_245106
