import Mathlib

/-!
# One-step regret bound for the optimistic extragradient update

Lesi Chen, Chengchang Liu, Luo Luo, and Jingzhao Zhang,
*Faster Newton Methods for Convex and Nonconvex Optimization in Gradient Complexity*,
Lemma 4.2, equations (6) and (7), arXiv v3.
https://arxiv.org/abs/2501.17488v3

The hint and the observed gradient determine two quadratic minimization updates on
the Euclidean ball. The regret against a comparator in that ball is bounded by the
change in squared distance, the squared prediction error, and two descent terms.
-/

namespace OMA.S_arxiv_2501_17488

open scoped InnerProductSpace

noncomputable def objective {E : Type*} [NormedAddCommGroup E] [InnerProductSpace ℝ E]
    (η : ℝ) (g v x : E) : ℝ :=
  ⟪g, x⟫_ℝ + (1 / (2 * η)) * ‖x - v‖ ^ 2

theorem main : ∀ {d : ℕ} {D η : ℝ} (_ : 0 < η)
    (g h v Δ w u : EuclideanSpace ℝ (Fin d)),
    let X := Metric.closedBall (0 : EuclideanSpace ℝ (Fin d)) D
    Δ ∈ X → w ∈ X → u ∈ X →
    IsMinOn (objective η h v) X Δ → IsMinOn (objective η g v) X w →
    ⟪g, Δ - u⟫_ℝ ≤
      (1 / (2 * η)) * ‖u - v‖ ^ 2 - (1 / (2 * η)) * ‖u - w‖ ^ 2 +
      η * ‖h - g‖ ^ 2 - (1 / (2 * η)) * ‖Δ - v‖ ^ 2 -
      (1 / (4 * η)) * ‖Δ - w‖ ^ 2 := by
  sorry

end OMA.S_arxiv_2501_17488
