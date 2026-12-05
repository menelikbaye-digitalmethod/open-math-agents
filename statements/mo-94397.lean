import Mathlib

/-!
# Is any Morse trajectory contained in a contractible open set?

Source: https://mathoverflow.net/questions/94397 (Orbicular, 18 April 2012)
Credit: @sobrien032

> Suppose $f$ is a Morse function on a Riemannian Hilbert manifold $M$. Let
> $p_{\pm}\in \text{Crit}(f)$ be given and fix some $u:R\rightarrow M$ which is an
> integral curve of $-\nabla f$ connecting $p_-$ and $p_+.$ Is it true that there is
> an open contractible set $U\subseteq M$ containing the image of $u$?

`main` states the affirmative claim for every such `f`, pair of critical points, and trajectory.

Conventions:
* The manifold is smooth, Hausdorff, and without boundary, modelled on a complete real inner
  product space of arbitrary dimension. Smoothness is Mathlib's `∞`.
* The Riemannian metric is strong, as usual for a Riemannian Hilbert manifold in Morse theory.
  Mathlib's `ContMDiffRiemannianMetric` uses smooth fiberwise inner products compatible with
  the tangent-fiber topology.
* Critical points are zeros of the manifold derivative. A Morse function is smooth and, at
  each critical point, its Hessian is a continuous linear isomorphism from the tangent space
  to the continuous dual. The second derivative is taken in the chart at the point, which
  suffices at a critical point because the first derivative vanishes there.
* The negative gradient is the inverse of the metric map to the continuous dual applied to
  the negative differential. That map is invertible for a strong Hilbert metric.
* A connecting trajectory is a Mathlib `IsMIntegralCurve` on all of ℝ, with the stated
  limits at negative and positive infinity. Coincident endpoints and constant trajectories
  are allowed. The open set contains the range of the curve, as required in the question.
  Contractibility uses the topology of the open set as a subtype of the manifold.
* All parts of the question are included.
-/

namespace OMA.S_mo_94397

open scoped Manifold ContDiff Topology
open Filter

/-- A smooth strong Riemannian metric on the tangent bundle of a real Hilbert manifold. -/
abbrev SmoothMetric (H : Type*) [NormedAddCommGroup H] [InnerProductSpace ℝ H]
    (M : Type*) [TopologicalSpace M] [ChartedSpace H M] [IsManifold 𝓘(ℝ,H) ∞ M] :=
  Bundle.ContMDiffRiemannianMetric 𝓘(ℝ,H) ∞ H (TangentSpace (M := M) 𝓘(ℝ,H))

variable {H : Type*} [NormedAddCommGroup H] [InnerProductSpace ℝ H]
variable {M : Type*} [TopologicalSpace M] [ChartedSpace H M] [IsManifold 𝓘(ℝ,H) ∞ M]

/-- A smooth real function with invertible Hessian at each critical point. -/
def IsMorse (f : M → ℝ) : Prop :=
  ContMDiff 𝓘(ℝ,H) 𝓘(ℝ,ℝ) ∞ f ∧
    ∀ x, mfderiv 𝓘(ℝ,H) 𝓘(ℝ,ℝ) f x = 0 →
      (fderiv ℝ (fderiv ℝ (f ∘ (chartAt H x).symm)) (chartAt H x x)).IsInvertible

/-- The tangent field whose metric pairing with a tangent vector equals minus the differential. -/
noncomputable def negativeGradient (g : SmoothMetric H M) (f : M → ℝ) (x : M) :
    TangentSpace 𝓘(ℝ,H) x :=
  (g.inner x).inverse (-mfderiv 𝓘(ℝ,H) 𝓘(ℝ,ℝ) f x)

/-- The image of a connecting negative gradient trajectory has a contractible open neighborhood. -/
theorem main :
    ∀ (H : Type*) [NormedAddCommGroup H] [InnerProductSpace ℝ H] [CompleteSpace H]
      (M : Type*) [TopologicalSpace M] [T2Space M] [ChartedSpace H M] [IsManifold 𝓘(ℝ,H) ∞ M]
      (g : SmoothMetric H M) (f : M → ℝ), IsMorse (H := H) f →
    ∀ (pMinus pPlus : M),
      mfderiv 𝓘(ℝ,H) 𝓘(ℝ,ℝ) f pMinus = 0 →
      mfderiv 𝓘(ℝ,H) 𝓘(ℝ,ℝ) f pPlus = 0 →
    ∀ (u : ℝ → M),
      IsMIntegralCurve u (negativeGradient g f) →
      Tendsto u atBot (𝓝 pMinus) →
      Tendsto u atTop (𝓝 pPlus) →
      ∃ U : Set M, IsOpen U ∧ Set.range u ⊆ U ∧ ContractibleSpace U := by
  sorry

end OMA.S_mo_94397
