import Mathlib

namespace OMA.S_mo_31934

open Set Metric

/-- Each disk is identified by its center in the Euclidean plane. -/
def Journey (S : Set ℂ) (v : ℂ → ℂ) (p q : ℂ) : Prop :=
  ∃ (T : ℝ) (γ : ℝ → ℂ), 0 < T ∧ γ 0 = p ∧ γ T = q ∧ ContinuousOn γ (Icc 0 T) ∧
    (∀ t ∈ Ico 0 T, HasDerivWithinAt γ 0 (Ici t) t ∨
      HasDerivWithinAt γ (v (γ t)) (Ici t) t) ∧
    ∀ t ∈ Icc 0 T, ∀ z ∈ S, z ≠ p → z ≠ q → Disjoint (ball (γ t) 1) (ball z 1)

def Admissible (A : ℝ) (S : Set ℂ) (v : ℂ → ℂ) : Prop :=
  S.Countable ∧ S.Pairwise (fun p q => Disjoint (ball p 1) (ball q 1)) ∧
  Differentiable ℝ v ∧ (∀ p ∈ S, v p = 0) ∧
  (∀ z, ‖fderiv ℝ v z (v z)‖ ≤ A) ∧
  ∀ p ∈ S, ∀ q ∈ S, p ≠ q → Journey S v p q

theorem main : ∀ (A : ℝ) (S : Set ℂ),
    (∃ v : ℂ → ℂ, Admissible A S v) ↔ 0 ≤ A ∧ S.Subsingleton := by sorry

end OMA.S_mo_31934
