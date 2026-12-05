import Mathlib

/-!
# Distance from a parametrized surface patch to the secant plane

Zhenyue Zhang and Zhong-Heng Tan, *Convergence Analysis of Discrete
Conformal Transformation*, Lemma 2.1, equation (2.8).
https://arxiv.org/abs/2210.10990

Sample the three vertices of a parameter triangle on a smooth surface.
If the Jacobian is Lipschitz in the Frobenius norm with constant C,
the distance of any mapped point in the triangle to the plane through
the three sampled vertices is at most C times the squared parameter
triangle diameter. Distance to the affine span is the absolute projection
distance in the lemma.
-/

open scoped Matrix.Norms.Frobenius NNReal

namespace OMA.S_arxiv_2210_10990

noncomputable def jacobian {m : ℕ}
    (f : EuclideanSpace ℝ (Fin 2) → EuclideanSpace ℝ (Fin m))
    (x : EuclideanSpace ℝ (Fin 2)) : Matrix (Fin m) (Fin 2) ℝ :=
  Matrix.toEuclideanLin.symm (fderiv ℝ f x).toLinearMap

theorem main : ∀ {m : ℕ}
    (f : EuclideanSpace ℝ (Fin 2) → EuclideanSpace ℝ (Fin m))
    (v : Fin 3 → EuclideanSpace ℝ (Fin 2)) (C : ℝ≥0),
    AffineIndependent ℝ v →
    AffineIndependent ℝ (f ∘ v) →
    (∀ x ∈ convexHull ℝ (Set.range v), DifferentiableAt ℝ f x) →
    LipschitzOnWith C (jacobian f) (convexHull ℝ (Set.range v)) →
    ∀ x ∈ convexHull ℝ (Set.range v),
      Metric.infDist (f x) (affineSpan ℝ (Set.range (f ∘ v))) ≤
        C * Metric.diam (convexHull ℝ (Set.range v)) ^ 2 := by
  sorry

end OMA.S_arxiv_2210_10990
