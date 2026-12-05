import Mathlib

/-!
# Topologies with the same convex closed sets

Source: https://mathoverflow.net/questions/235386
Credit: @red_alert

The question asks whether two Hausdorff vector topologies `τ₁` and `τ₂` on a real vector space `X`
(not necessarily locally convex) that admit the same continuous linear functionals must have the
same closed convex sets.

Reading choices:
* `X` is a real vector space (`AddCommGroup X`, `Module ℝ X`) in `Type`.
* Both `τ₁` and `τ₂` are Hausdorff (`T2Space`) vector topologies (`IsTopologicalAddGroup`,
  `ContinuousSMul ℝ X`).
* Continuous linear functionals are `X →ₗ[ℝ] ℝ` continuous with respect to the respective topology.
* `main` states the universal affirmative claim; it is false (the proof file refutes it via
  `OMA.disproof`).
-/

namespace OMA.S_mo_235386

/-- The claim that two Hausdorff vector topologies on a real vector space with the same
continuous linear functionals must have the same closed convex sets. -/
theorem main : ∀ (X : Type) [AddCommGroup X] [Module ℝ X] (τ₁ τ₂ : TopologicalSpace X),
    @T2Space X τ₁ → @T2Space X τ₂ →
    @IsTopologicalAddGroup X τ₁ _ → @ContinuousSMul ℝ X _ _ τ₁ →
    @IsTopologicalAddGroup X τ₂ _ → @ContinuousSMul ℝ X _ _ τ₂ →
    (∀ f : X →ₗ[ℝ] ℝ, @Continuous X ℝ τ₁ _ f ↔ @Continuous X ℝ τ₂ _ f) →
    ∀ C : Set X, Convex ℝ C → (@IsClosed X τ₁ C ↔ @IsClosed X τ₂ C) := by
  sorry

end OMA.S_mo_235386
