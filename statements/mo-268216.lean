import Mathlib

namespace OMA.S_mo_268216

/-- Eigenvalue upper bounds in Lovász's minimum-largest-eigenvalue formulation. -/
def thetaBounds {V : Type*} [Fintype V] (G : SimpleGraph V) : Set ℝ :=
  {t | ∃ M : V → V → ℝ, (∀ u v, M u v = M v u) ∧
    (∀ u v, ¬ G.Adj u v → M u v = 1) ∧
    ∀ x : V → ℝ, (∑ u, x u * ∑ v, M u v * x v) ≤ t * ∑ u, (x u) ^ 2}

theorem main : ∀ (r s : ℕ), 0 < r → 0 < s →
    ∃ (G : SimpleGraph (Fin s × Fin r)) (label : Fin s × Fin r ≃ Fin (r * s)),
      (∀ u v, G.Adj u v ↔ (label u).val % s ≠ (label v).val % s) ∧
      IsLeast (thetaBounds G) (r : ℝ) := by
  sorry

end OMA.S_mo_268216
