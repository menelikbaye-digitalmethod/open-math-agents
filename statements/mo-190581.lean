import Mathlib

/-!
# Continuous family of constant scalar curvature metrics

Source: https://mathoverflow.net/questions/190581
Credit: @fengerzh

State the problem EXACTLY as the source states it: same quantifiers, same ranges, no simplification.
Do not prove it here: the theorem body stays `sorry`. A person reviews the translation before merging.
-/

namespace OMA.S_mo_190581

-- Coordinate curvature and metric measure adapted from statements/arxiv-2611.33646.lean.
open Manifold Bundle MeasureTheory Filter
open scoped Manifold ContDiff BigOperators Bundle ENNReal Topology

abbrev Model (n : ℕ) := EuclideanSpace ℝ (Fin n)

abbrev SmoothMetric (n : ℕ) (M : Type) [TopologicalSpace M]
    [ChartedSpace (Model n) M] [IsManifold (𝓡 n) ∞ M] :=
  Bundle.ContMDiffRiemannianMetric (𝓡 n) ∞ (Model n) (TangentSpace (𝓡 n) (M := M))

/-- Pull the tangent metric back by the inverse of a chart. -/
noncomputable def chartMetric {n : ℕ} {M : Type} [TopologicalSpace M]
    [ChartedSpace (Model n) M] [IsManifold (𝓡 n) ∞ M] (g : SmoothMetric n M) (p : M) (x : Model n) :
    Matrix (Fin n) (Fin n) ℝ :=
  let inv := (chartAt (Model n) p).symm
  let D := mfderiv (𝓡 n) (𝓡 n) inv x
  fun i j =>
    g.inner (inv x) (D (EuclideanSpace.single i 1)) (D (EuclideanSpace.single j 1))

noncomputable def coordinateDerivative {n : ℕ} (i : Fin n)
    (f : Model n → ℝ) (x : Model n) : ℝ :=
  fderiv ℝ f x (EuclideanSpace.single i 1)

/-- Christoffel symbols of the Levi-Civita connection in the chart. -/
noncomputable def christoffel {n : ℕ} (g : Model n → Matrix (Fin n) (Fin n) ℝ)
    (x : Model n) (a i j : Fin n) : ℝ :=
  (1 / 2 : ℝ) * ∑ b, ((g x)⁻¹) a b *
    (coordinateDerivative i (fun y => g y j b) x +
      coordinateDerivative j (fun y => g y i b) x -
      coordinateDerivative b (fun y => g y i j) x)

/-- The upper component a of the curvature of the coordinate triple i, j, k. -/
noncomputable def curvature {n : ℕ} (g : Model n → Matrix (Fin n) (Fin n) ℝ)
    (x : Model n) (a i j k : Fin n) : ℝ :=
  coordinateDerivative i (fun y => christoffel g y a j k) x -
    coordinateDerivative j (fun y => christoffel g y a i k) x +
    ∑ b, (christoffel g x a i b * christoffel g x b j k -
      christoffel g x a j b * christoffel g x b i k)

abbrev ChartMetric (n : ℕ) := Model n → Matrix (Fin n) (Fin n) ℝ

/-- The Ricci contraction with positive scalar curvature on a round sphere. -/
noncomputable def ricci {n : ℕ} (g : ChartMetric n) (x : Model n) (j k : Fin n) : ℝ :=
  ∑ a, curvature g x a a j k

noncomputable def scalar {n : ℕ} (g : ChartMetric n) (x : Model n) : ℝ :=
  ∑ i, ∑ j, ((g x)⁻¹) i j * ricci g x i j

variable {n : ℕ} {M : Type} [TopologicalSpace M] [T3Space M]
    [ChartedSpace (Model n) M] [IsManifold (𝓡 n) ∞ M]

/-- The dimensional normalization cancels when total volumes are compared. -/
noncomputable def metricVolume (g : SmoothMetric n M) : ℝ≥0∞ :=
  letI : RiemannianBundle (TangentSpace (𝓡 n) (M := M)) := ⟨g.toRiemannianMetric⟩
  letI : IsContinuousRiemannianBundle (Model n) (TangentSpace (𝓡 n) (M := M)) :=
    ⟨g.inner, g.toContinuousRiemannianMetric.continuous, fun _ _ _ => rfl⟩
  letI := EMetricSpace.ofRiemannianMetric (𝓡 n) M
  letI : MeasurableSpace M := borel M
  letI : BorelSpace M := ⟨rfl⟩
  Measure.hausdorffMeasure (n : ℝ) (Set.univ : Set M)

abbrev Time := Set.Icc (0 : ℝ) 1

/-- Continuity in the smooth topology: joint continuity of each spatial
derivative of the metric coefficients on the open coordinate domain. -/
def smoothTopologyPath (g : Time → SmoothMetric n M) : Prop :=
  ∀ (p : M) (i j : Fin n) (k : ℕ),
    ContinuousOn (fun z : Time × Model n =>
      iteratedFDeriv ℝ k (fun x => chartMetric (g z.1) p x i j) z.2)
      (Set.univ ×ˢ (chartAt (Model n) p).target)

def isometricMetrics (g h : SmoothMetric n M) : Prop :=
  ∃ e : M ≃ₜ M, ContMDiff (𝓡 n) (𝓡 n) ∞ e ∧
    ContMDiff (𝓡 n) (𝓡 n) ∞ e.symm ∧ ∀ p v w,
      g.inner p v w = h.inner (e p) (mfderiv (𝓡 n) (𝓡 n) e p v)
        (mfderiv (𝓡 n) (𝓡 n) e p w)

def requestedFamily (g : Time → SmoothMetric n M) : Prop :=
  smoothTopologyPath g ∧
  (∃ c : ℝ, ∀ t p, scalar (chartMetric (g t) p) (chartAt (Model n) p p) = c) ∧
  (∀ s t, ∃ u : M → ℝ, ContMDiff (𝓡 n) 𝓘(ℝ, ℝ) ∞ u ∧
    ∀ p, 0 < u p ∧ ∀ v w, (g t).inner p v w = u p * (g s).inner p v w) ∧
  (∀ s t, metricVolume (g s) = metricVolume (g t)) ∧
  (∀ s t, s ≠ t → ¬ isometricMetrics (g s) (g t))

theorem main :
    ∃ (n : ℕ) (M : Type) (_ : TopologicalSpace M) (_ : T3Space M)
      (_ : CompactSpace M) (_ : ChartedSpace (Model n) M)
      (_ : IsManifold (𝓡 n) ∞ M) (g : Time → SmoothMetric n M), requestedFamily g := by
  sorry

end OMA.S_mo_190581
