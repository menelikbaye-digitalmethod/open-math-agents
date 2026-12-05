import Mathlib

namespace OMA.S_mo_250944

/-- A transverse direction of exact norm increase is equivalent to a
contractive linear retraction from a strictly larger subspace.
In an inner product space, orthogonality gives such a direction for
every proper finite-dimensional subspace. Reflexivity alone is
insufficient, as the zero-sum plane of real three-dimensional `ℓ∞` shows. -/
theorem main :
    (∀ (X : Type) [NormedAddCommGroup X] [NormedSpace ℝ X] (E : Submodule ℝ X),
      (∃ x : X, x ∉ E ∧ ∀ y ∈ E, ∀ a : ℝ, ‖y‖ ≤ ‖y + a • x‖) ↔
        ∃ (F : Submodule ℝ X) (hEF : E ≤ F), F ≠ E ∧
          ∃ P : F →ₗ[ℝ] E, (∀ y : E, P (Submodule.inclusion hEF y) = y) ∧
            ∀ z : F, ‖P z‖ ≤ ‖z‖) ∧
    (∀ (X : Type) [NormedAddCommGroup X] [InnerProductSpace ℝ X]
      (E : Submodule ℝ X) [FiniteDimensional ℝ E], E ≠ ⊤ →
      ∃ x : X, x ∉ E ∧ ∀ y ∈ E, ∀ a : ℝ, ‖y‖ ≤ ‖y + a • x‖) ∧
    ¬ ∃ x : Fin 3 → ℝ, x ≠ 0 ∧
      ∀ y : Fin 3 → ℝ, (∑ i, y i) = 0 → ∀ a : ℝ, ‖y‖ ≤ ‖y + a • x‖ := by
  sorry

end OMA.S_mo_250944
