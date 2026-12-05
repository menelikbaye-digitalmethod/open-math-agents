import Mathlib

/-! MathOverflow 418206, Kevin Beanland (2022),
https://mathoverflow.net/questions/418206. Weak convergence of nets is tested
on all continuous real linear functionals. Lower bounds on the infimum of
the distances are written pointwise. `B_X` is the closed unit ball. -/
namespace OMA.S_mo_418206

open Filter
open scoped Topology

def NetCondition {X : Type} [NormedAddCommGroup X] [NormedSpace ℝ X]
    (S : Set X) (τ σ : ℝ) : Prop :=
  ∀ (I : Type) [Preorder I] [IsDirectedOrder I] [Nonempty I] (u : I → X) (x : X),
    (∀ i, u i ∈ S) → (∀ φ : X →L[ℝ] ℝ, Tendsto (fun i => φ (u i)) atTop (𝓝 (φ x))) →
    (∀ i, τ ≤ ‖u i - x‖) → ‖x‖ ≤ 1 - σ

theorem main : ∃ b a : ℝ, 0 < b ∧ b < 1 ∧ 1 < a ∧
    ∀ (X : Type) [NormedAddCommGroup X] [NormedSpace ℝ X] [CompleteSpace X]
      (K : Set X), K ⊆ Metric.closedBall 0 1 →
      closure (convexHull ℝ K) = Metric.closedBall 0 1 →
      ∀ τ σ : ℝ, 0 < τ → τ < 1 → 0 < σ → σ < 1 →
      (NetCondition (Metric.closedBall (0 : X) 1) τ σ ↔ NetCondition K (b * τ) (a * σ)) := by
  sorry

end OMA.S_mo_418206
