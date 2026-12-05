import Mathlib

namespace OMA.S_mo_498003

open scoped ZeroAtInfty

/-- Question 2 asks for an orthogonal Schauder basis with an unconditionally
convergent expansion for each vector, over any discrete index set. -/
theorem main :
    ∀ (p : ℕ) [Fact p.Prime] (X : Type) [TopologicalSpace X] [DiscreteTopology X]
      (B : C₀(X, ℚ_[p]) →ₗ[ℚ_[p]] C₀(X, ℚ_[p]) →ₗ[ℚ_[p]] ℚ_[p]),
      (∀ x y, B x y = B y x) →
      (∀ x, sSup ((fun y => ‖B x y‖) '' {y | ‖y‖ ≤ 1}) = ‖x‖) →
      ∃ (ι : Type) (e : ι → C₀(X, ℚ_[p])),
        (∀ i j, i ≠ j → B (e i) (e j) = 0) ∧
        (∀ x, ∃! a : ι → ℚ_[p], HasSum (fun i => a i • e i) x) := by sorry

end OMA.S_mo_498003
