import Mathlib

/-!
# Closedness under conditional Wasserstein constraints

Source: https://mathoverflow.net/questions/265841
Credit: @matteson

The source assumes a bounded Polish metric space. Its explicitly stated Feller
condition is weak continuity of the transition probabilities. The closed
Wasserstein ball is expressed using the Kantorovich dual formula in the source.
All Lipschitz test functions are integrable for these probability measures
because the underlying metric space is bounded. As in the displayed source
formula, the constraints are required for every Markov-kernel disintegration;
such disintegrations exist and agree almost everywhere on Polish spaces.
-/

open MeasureTheory ProbabilityTheory

namespace OMA.S_mo_265841

variable {E : Type*} [MetricSpace E] [MeasurableSpace E]

/-- The inequality W₁(μ,ν) ≤ ε, using the source's dual formula. -/
def WassersteinBall (μ ν : Measure E) (ε : ℝ) : Prop :=
  ∀ f : E → ℝ, LipschitzWith 1 f →
    (∫ x, f x ∂μ) - (∫ x, f x ∂ν) ≤ ε

def kernelProbability (π : Kernel E E) [IsMarkovKernel π] (x : E) :
    ProbabilityMeasure E := ⟨π x, inferInstance⟩

/-- Every disintegration satisfies the initial and conditional ball constraints. -/
def Admissible [BorelSpace E] (θ : ProbabilityMeasure E)
    (π : Kernel E E) (ε : ℝ) : Set (ProbabilityMeasure (E × E)) :=
  {μ | ∀ (μ₁ : ProbabilityMeasure E) (K : Kernel E E),
    IsMarkovKernel K →
    (μ : Measure (E × E)) = (μ₁ : Measure E).compProd K →
    WassersteinBall (μ₁ : Measure E) (θ : Measure E) ε ∧
      ∀ᵐ x ∂(μ₁ : Measure E), WassersteinBall (K x) (π x) ε}

theorem main :
    ∀ [CompleteSpace E] [TopologicalSpace.SeparableSpace E] [BorelSpace E],
    (∃ C : ℝ, ∀ x y : E, dist x y ≤ C) →
    ∀ (ε : ℝ), 0 < ε → ∀ (θ : ProbabilityMeasure E)
    (π : Kernel E E) [IsMarkovKernel π],
    Continuous (kernelProbability π) → IsClosed (Admissible θ π ε) := by
  sorry

end OMA.S_mo_265841
