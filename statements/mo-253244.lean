import Mathlib

/-!
# The center detects nontrivial semidirect products of abelian groups

Source: https://mathoverflow.net/questions/253244
Credit: @marcusbuffett
-/

namespace OMA.S_mo_253244

open SemidirectProduct

/-- The center is an algebraic invariant of the topological group. Its
coordinate description applies to arbitrary actions, and gives a complete
test for agreement with the direct product when both factors are abelian. -/
theorem main :
    (∀ (A B : Type*) [Group A] [Group B] (ρ : B →* MulAut A) (z : A ⋊[ρ] B),
      z ∈ Subgroup.center (A ⋊[ρ] B) ↔
        (∀ a : A, a * z.left = z.left * ρ z.right a) ∧
        (∀ b : B, ρ b z.left = z.left ∧ b * z.right = z.right * b)) ∧
    (∀ (A B : Type*) [CommGroup A] [CommGroup B] (ρ : B →* MulAut A),
      Nonempty ((A ⋊[ρ] B) ≃* (A × B)) ↔ ∀ b : B, ∀ a : A, ρ b a = a) := by
  sorry

end OMA.S_mo_253244
