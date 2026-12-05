import Mathlib

/-!
# The convergence guarantees of the non-Euclidean Broximal Point Method

Source: https://arxiv.org/abs/2510.00823 (Theorem 3).
A proper extended-real objective is represented by its real values on its
nonempty effective domain. The closedness condition is on its epigraph.
-/

open scoped BigOperators

namespace OMA.S_arxiv_2510_00823

def ballStep {E : Type} [NormedAddCommGroup E] (f : E → ℝ) (D : Set E)
    (x y : E) (r : ℝ) : Prop :=
  y ∈ D ∩ Metric.closedBall x r ∧ IsMinOn f (D ∩ Metric.closedBall x r) y

/-- A ball minimization step finds a global minimizer when one is reachable,
otherwise reaches the boundary, and contracts the objective gap. In the
differentiable case the dual derivative norms also obey both bounds. -/
theorem main :
    ∀ (E : Type) [NormedAddCommGroup E] [NormedSpace ℝ E]
      (f : E → ℝ) (D : Set E) (z : E) (x : ℕ → E) (r : ℕ → ℝ),
      ConvexOn ℝ D f →
      IsClosed {p : E × ℝ | p.1 ∈ D ∧ f p.1 ≤ p.2} →
      z ∈ D → IsMinOn f D z → x 0 ∈ D →
      (∀ k, 0 < r k) →
      (∀ k, ballStep f D (x k) (x (k + 1)) (r k)) →
      (∀ k,
        ((∃ y ∈ D ∩ Metric.closedBall (x k) (r k), f y = f z) → f (x (k + 1)) = f z) ∧
        ((¬ ∃ y ∈ D ∩ Metric.closedBall (x k) (r k), f y = f z) →
          ‖x (k + 1) - x k‖ = r k) ∧
        f (x (k + 1)) - f z ≤
          (1 + r k / ‖x (k + 1) - z‖)⁻¹ * (f (x k) - f z)) ∧
      (D = Set.univ → Differentiable ℝ f →
        (∀ k, ‖fderiv ℝ f (x (k + 1))‖ ≤ ‖fderiv ℝ f (x k)‖) ∧
        ∀ K : ℕ, 0 < K →
          (∑ k ∈ Finset.range K,
            (r k / (∑ j ∈ Finset.range K, r j)) * ‖fderiv ℝ f (x (k + 1))‖) ≤
          (f (x 0) - f z) / (∑ j ∈ Finset.range K, r j)) := by
  sorry

end OMA.S_arxiv_2510_00823
