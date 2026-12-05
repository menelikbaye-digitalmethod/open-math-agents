import Mathlib

/-!
# Polynomial objects in any concrete category

Source: https://mathoverflow.net/questions/365809
Credit: @marcusbuffett
-/

namespace OMA.S_mo_365809

open scoped BigOperators

/-- Adjoining one unconstrained element gives the free product with the
infinite cyclic group for groups, and the direct sum with one copy of the
scalar ring for modules. -/
theorem main :
    (∀ (A B : Type) [Group A] [Group B] (f : A →* B) (b : B),
      ∃! lift : Monoid.Coprod A (Multiplicative ℤ) →* B,
        lift.comp Monoid.Coprod.inl = f ∧ lift (Monoid.Coprod.inr (Multiplicative.ofAdd 1)) = b) ∧
    (∀ (R A B : Type) [Ring R] [AddCommGroup A] [AddCommGroup B]
      [Module R A] [Module R B] (f : A →ₗ[R] B) (b : B),
      ∃! lift : A × R →ₗ[R] B,
        lift.comp (LinearMap.inl R A R) = f ∧ lift (0, 1) = b) := by sorry

end OMA.S_mo_365809
