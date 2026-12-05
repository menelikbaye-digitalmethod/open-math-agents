import Mathlib

/-!
# Subgradients are bounded away from zero in the sharpness tube

Damek Davis, Dmitriy Drusvyatskiy, and Vasileios Charisopoulos,
*Stochastic algorithms with geometric step decay converge linearly on sharp
functions*, Lemma B.1.
https://arxiv.org/abs/1907.09547

For an η-weakly convex loss with sharpness constant μ, the distance from
zero to the subgradient plus the constraint normal cone is at least
(1 − γ / 2) μ at every nonoptimal feasible point within γ μ / η of the
solution set. Extended distance assigns infinity to the empty set.
-/

open scoped InnerProductSpace

namespace OMA.S_arxiv_1907_09547

def weakSubgrad {n : ℕ} (f : EuclideanSpace ℝ (Fin n) → ℝ)
    (U : Set (EuclideanSpace ℝ (Fin n))) (η : ℝ) (x : EuclideanSpace ℝ (Fin n)) :
    Set (EuclideanSpace ℝ (Fin n)) :=
  {v | ∀ z ∈ U, f x + ⟪v, z - x⟫_ℝ ≤ f z + η / 2 * ‖z - x‖ ^ 2}

def normalCone {n : ℕ} (X : Set (EuclideanSpace ℝ (Fin n)))
    (x : EuclideanSpace ℝ (Fin n)) : Set (EuclideanSpace ℝ (Fin n)) :=
  {w | ∀ z ∈ X, ⟪w, z - x⟫_ℝ ≤ 0}

theorem main : ∀ (n : ℕ) (f : EuclideanSpace ℝ (Fin n) → ℝ)
    (X U : Set (EuclideanSpace ℝ (Fin n))) (η μ γ m : ℝ),
    X ⊆ U → Convex ℝ X → IsOpen U →
    ConvexOn ℝ U (fun x => f x + η / 2 * ‖x‖ ^ 2) →
    0 < η → 0 < μ → 0 < γ → γ < 2 →
    (∀ z ∈ X, m ≤ f z) →
    let S := {z ∈ X | f z = m}
    S.Nonempty → IsClosed S →
    (∀ z ∈ X, μ * Metric.infDist z S ≤ f z - m) →
    ∀ x ∈ X, x ∉ S → Metric.infDist x S ≤ γ * μ / η →
      ENNReal.ofReal ((1 - γ / 2) * μ) ≤
        Metric.infEDist 0 {v | ∃ a ∈ weakSubgrad f U η x, ∃ b ∈ normalCone X x, a + b = v} := by
  sorry

end OMA.S_arxiv_1907_09547
