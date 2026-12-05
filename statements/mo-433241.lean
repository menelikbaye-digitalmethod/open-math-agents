import Mathlib

namespace OMA.S_mo_433241

theorem main : ∀ (n : ℕ) (γ : C(Circle, Fin n → ℝ)),
    let S := Set.range γ
    let P := ∃ K : Set (Fin n → ℝ), Convex ℝ K ∧
      (interior K).Nonempty ∧ S ⊆ frontier K
    (P ↔ S ⊆ frontier (convexHull ℝ S)) ∧
    (P ↔ ∀ x ∈ S, ∃ f : (Fin n → ℝ) →L[ℝ] ℝ, f ≠ 0 ∧ ∀ y ∈ S, f y ≤ f x) := by sorry

end OMA.S_mo_433241
