import Mathlib

/-!
# Different invariants of group actions from isomorphic subgroups

Source: https://mathoverflow.net/questions/435194
Credit: @marcusbuffett
-/

namespace OMA.S_mo_435194

open scoped BigOperators

open scoped BigOperators

-- Translate the center of the cube to zero and scale the edge length to two.
-- With the sup norm the centered cube is the closed unit ball. A subgroup
-- acts through its representation on the centered coordinates.
theorem main :
    ∀ (n : ℕ) (H : Type) [Group H] [Fintype H]
      (ρ : Representation ℝ H (Fin n → ℝ)),
      (∀ h, Set.MapsTo (ρ h) (Metric.closedBall 0 1) (Metric.closedBall 0 1)) →
      ∃ d : ℕ, (d : ℝ) = (Nat.card H : ℝ)⁻¹ * ∑ h : H, ρ.character h ∧
        Nonempty ((Metric.closedBall (0 : ρ.invariants) 1) ≃ₜ
          (Metric.closedBall (0 : Fin d → ℝ) 1)) := by
  sorry

end OMA.S_mo_435194
