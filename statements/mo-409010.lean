import Mathlib

/-!
# Approximation of a linear functional by linear continuous functionals

Source: https://mathoverflow.net/questions/409010
-/

namespace OMA.S_mo_409010

/-- Let `X` be a complex locally convex space, `T ⊆ X` a balanced convex compact set,
`B ⊆ X` a barrel (closed, convex, balanced, absorbing), and `f : X →ₗ[ℂ] ℂ` a linear
functional whose restriction to `T` is continuous and satisfies `‖f x‖ ≤ 1` for all `x ∈ B`.
Then for every `ε > 0`, there exists a continuous linear functional `g : X →L[ℂ] ℂ` such that
`‖g x‖ ≤ 1` for all `x ∈ B` and `‖f x - g x‖ < ε` for all `x ∈ T`. -/
theorem main :
    ∀ (X : Type) [AddCommGroup X] [Module ℂ X] [TopologicalSpace X]
      [IsTopologicalAddGroup X] [ContinuousSMul ℂ X] [LocallyConvexSpace ℝ X]
      (T B : Set X) (f : X →ₗ[ℂ] ℂ),
      Balanced ℂ T → Convex ℝ T → IsCompact T →
      IsClosed B → Convex ℝ B → Balanced ℂ B → Absorbent ℂ B →
      ContinuousOn f T →
      (∀ x ∈ B, ‖f x‖ ≤ 1) →
      ∀ ε : ℝ, 0 < ε →
        ∃ g : X →L[ℂ] ℂ, (∀ x ∈ B, ‖g x‖ ≤ 1) ∧ ∀ x ∈ T, ‖f x - g x‖ < ε := by
  sorry

end OMA.S_mo_409010
