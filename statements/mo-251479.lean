import Mathlib

namespace OMA.S_mo_251479

/--
Title: Perturbation results for statistical estimators
Source: https://mathoverflow.net/questions/251479

A deterministic sufficient-condition theorem, hence applicable to every
realization of random samples and perturbations. The sample space is R^n,
the estimator takes values in a normed parameter space, and the parametric
model consists of probability densities on R, represented in L1. On convex
sample and parameter regions, bounded derivatives of the estimator and of
the L1-valued density map imply a quantitative L1 perturbation bound.
The sample norm is the maximum absolute coordinate perturbation.
-/
theorem main :
    ∀ {n : ℕ} {E : Type*} [NormedAddCommGroup E] [NormedSpace ℝ E]
      (T : (Fin n → ℝ) → E)
      (p : E → MeasureTheory.Lp ℝ 1 (MeasureTheory.volume : MeasureTheory.Measure ℝ))
      (U : Set (Fin n → ℝ)) (V : Set E) (C K : ℝ),
      Convex ℝ U → Convex ℝ V → 0 ≤ C → 0 ≤ K →
      Set.MapsTo T U V →
      (∀ θ ∈ V, (∀ᵐ t ∂MeasureTheory.volume, 0 ≤ (p θ) t) ∧
        (∫ t : ℝ, (p θ) t) = 1) →
      (∀ z ∈ U, DifferentiableAt ℝ T z) →
      (∀ z ∈ U, ‖fderiv ℝ T z‖ ≤ C) →
      (∀ θ ∈ V, DifferentiableAt ℝ p θ) →
      (∀ θ ∈ V, ‖fderiv ℝ p θ‖ ≤ K) →
      ∀ x δ : Fin n → ℝ, x ∈ U → x + δ ∈ U →
        ‖p (T (x + δ)) - p (T x)‖ ≤ K * C * ‖δ‖ := by
  sorry

end OMA.S_mo_251479
