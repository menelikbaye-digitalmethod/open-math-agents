import Mathlib

/-!
MathOverflow 361027, Is the Lyapunov exponent a continuous function of the invariant measure?
Source: https://mathoverflow.net/questions/361027

The question asks whether, for a fixed diffeomorphism of a manifold, the largest
Lyapunov exponent varies continuously with the invariant probability measure in
the weak topology. Tangent operator norms come from the smooth Riemannian metric.
The pointwise top exponent is the limit of the logarithmic derivative growth
rates. For measures that may be nonergodic, the top exponent with respect to the
measure is the integral of the pointwise top exponent. We use the invariant
probability measures for which this pointwise limit exists almost everywhere
and is integrable. ProbabilityMeasure carries the topology of convergence
against bounded continuous tests.

The MathOverflow reply 361040 recommends a survey without settling the claim.
Credit: @mjkang-estrella
-/

namespace OMA.S_mo_361027

open MeasureTheory Filter Manifold Bundle
open scoped ContDiff Topology ENNReal

variable {E M : Type} [NormedAddCommGroup E] [NormedSpace ℝ E]
  [TopologicalSpace M] [ChartedSpace E M]

noncomputable def growth
    [RiemannianBundle (fun x : M ↦ TangentSpace 𝓘(ℝ, E) x)]
    (f : M → M) (x : M) (n : ℕ) : ℝ :=
  Real.log ‖mfderiv 𝓘(ℝ, E) 𝓘(ℝ, E) (f^[n]) x‖ / n

noncomputable def topExponent
    [RiemannianBundle (fun x : M ↦ TangentSpace 𝓘(ℝ, E) x)]
    (f : M → M) (x : M) : ℝ :=
  limsup (growth (E := E) f x) atTop

def Admissible
    [RiemannianBundle (fun x : M ↦ TangentSpace 𝓘(ℝ, E) x)]
    [MeasurableSpace M] (f : M → M) (μ : ProbabilityMeasure M) : Prop :=
  MeasurePreserving f (μ : Measure M) (μ : Measure M) ∧
    Integrable (topExponent (E := E) f) (μ : Measure M) ∧
    ∀ᵐ x ∂(μ : Measure M), Tendsto (growth (E := E) f x) atTop (𝓝 (topExponent (E := E) f x))

theorem main : ∀ (E M : Type) [NormedAddCommGroup E] [NormedSpace ℝ E]
    [FiniteDimensional ℝ E] [Nontrivial E]
    [TopologicalSpace M] [T2Space M] [SecondCountableTopology M]
    [ChartedSpace E M] [IsManifold 𝓘(ℝ, E) ∞ M] [MeasurableSpace M] [BorelSpace M]
    [RiemannianBundle (fun x : M ↦ TangentSpace 𝓘(ℝ, E) x)]
    [IsContMDiffRiemannianBundle 𝓘(ℝ, E) ∞ E (fun x : M ↦ TangentSpace 𝓘(ℝ, E) x)]
    (f : M ≃ M),
    ContMDiff 𝓘(ℝ, E) 𝓘(ℝ, E) ∞ f → ContMDiff 𝓘(ℝ, E) 𝓘(ℝ, E) ∞ f.symm →
    Continuous (fun μ : {μ : ProbabilityMeasure M // Admissible (E := E) f μ} =>
      ∫ x, topExponent (E := E) f x ∂(μ.val : Measure M)) := by
  sorry

end OMA.S_mo_361027
