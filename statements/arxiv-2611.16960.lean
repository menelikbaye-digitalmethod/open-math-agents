import Mathlib

namespace OMA.S_arxiv_2611_16960

open scoped ContDiff RealInnerProductSpace

abbrev Point := EuclideanSpace ℝ (Fin 3)
abbrev MetricField := Point → Point →L[ℝ] Point →L[ℝ] ℝ

/-- A smooth ambient representative of a metric on the unit sphere. Only the
restriction of its bilinear form to the tangent planes enters the metric. -/
def IsSphereMetric (g : MetricField) : Prop :=
  ContDiff ℝ ∞ g ∧
    ∀ p : Point, ‖p‖ = 1 →
      (∀ u v : Point, g p u v = g p v u) ∧
      (∀ u : Point, u ≠ 0 → 0 < g p u u)

/-- The covariant acceleration of a sphere-valued curve, tested against
each tangent vector via the Euler–Lagrange equation for the metric energy. -/
def IsCovariantAcceleration (g : MetricField) (γ : ℝ → Point)
    (t : ℝ) (a : Point) : Prop :=
  ⟪γ t, a⟫ = 0 ∧
    ∀ w : Point, ⟪γ t, w⟫ = 0 →
      g (γ t) a w =
        deriv (fun s : ℝ => g (γ s) (deriv γ s) w) t -
          (1 / 2 : ℝ) * fderiv ℝ (fun p : Point => g p (deriv γ t) (deriv γ t)) (γ t) w

/-- A smooth simple closed curve parametrized by arc length with geodesic
curvature of magnitude c. -/
def HasEmbeddedCurve (g : MetricField) (c : ℝ) : Prop :=
  ∃ T : ℝ, 0 < T ∧ ∃ γ : ℝ → Point,
    Function.Periodic γ T ∧ Set.InjOn γ (Set.Ico 0 T) ∧ ContDiff ℝ ∞ γ ∧
    ∀ t : ℝ, ‖γ t‖ = 1 ∧ g (γ t) (deriv γ t) (deriv γ t) = 1 ∧
      ∃ a : Point, IsCovariantAcceleration g γ t a ∧ g (γ t) a a = c ^ 2

/-- Ketover's constant-curvature counterexample to Novikov's conjecture. -/
theorem main : ∃ g : MetricField, IsSphereMetric g ∧ ¬HasEmbeddedCurve g (1 / 2) := by
  sorry

end OMA.S_arxiv_2611_16960
