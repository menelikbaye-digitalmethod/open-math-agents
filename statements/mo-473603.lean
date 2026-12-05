import Mathlib

/-!
# Strict contractions with unit gradient on complete Riemannian manifolds

Source: https://mathoverflow.net/questions/473603
Credit: @romechenko

The model is a nonempty smooth Riemannian manifold with its complete
intrinsic metric. The positive-dimensional case is the question under the
usual convention. In dimension zero the gradient is zero. The operator norm of the differential of a
real function is the length of its Riemannian gradient. The chart
condition specifies the null sets of Riemannian volume.
-/

open Bundle MeasureTheory Manifold
open scoped ContDiff

namespace OMA.S_mo_473603

abbrev Model (n : ℕ) := EuclideanSpace ℝ (Fin n)

def HasVolumeNullSets {n : ℕ} {M : Type*} [MetricSpace M] [ChartedSpace (Model n) M]
    [MeasurableSpace M] (μ : Measure M) : Prop :=
  ∀ x : M, let c := chartAt (Model n) x
    (Measure.map c (μ.restrict c.source)) ≪ (volume.restrict c.target) ∧
      (volume.restrict c.target) ≪ (Measure.map c (μ.restrict c.source))

theorem main :
    ∀ (n : ℕ) (M : Type) [MetricSpace M] [CompleteSpace M] [SecondCountableTopology M] [Nonempty M]
      [ChartedSpace (Model n) M] [IsManifold 𝓘(ℝ, Model n) ∞ M]
      [RiemannianBundle (fun x : M => TangentSpace 𝓘(ℝ, Model n) x)]
      [IsContMDiffRiemannianBundle 𝓘(ℝ, Model n) ∞ (Model n)
        (fun x : M => TangentSpace 𝓘(ℝ, Model n) x)]
      [IsRiemannianManifold 𝓘(ℝ, Model n) M]
      [MeasurableSpace M] [BorelSpace M] (μ : Measure M),
      HasVolumeNullSets (n := n) μ → (0 < n ↔
      ∃ f : M → ℝ, LipschitzWith 1 f ∧
        (∀ x y, x ≠ y → |f x - f y| < dist x y) ∧
        ∀ᵐ x ∂μ, MDifferentiableAt 𝓘(ℝ, Model n) 𝓘(ℝ, ℝ) f x ∧
          ‖mfderiv 𝓘(ℝ, Model n) 𝓘(ℝ, ℝ) f x‖ = 1) := by
  sorry

end OMA.S_mo_473603
