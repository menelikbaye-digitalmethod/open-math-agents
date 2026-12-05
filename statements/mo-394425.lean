import Mathlib
/-! # Other hyperelliptic covers of the j=0 elliptic curve
https://mathoverflow.net/questions/394425

An explicit polynomial-model answer: y²=F(t) maps by (u(t),y) to E.
The separable fibers of u have degree p, so this cover is separable,
unlike either listed power cover of the same degree. -/
namespace OMA.S_mo_394425
open Polynomial
theorem main : ∀ (K : Type) [Field K] [Finite K] (p : ℕ) [Fact p.Prime] [CharP K p],
  3 < p → ∀ b : K, (¬ ∃ r : K, r^2 = b) → (¬ ∃ r : K, r^3 = b) →
  ∃ u F : K[X], F = u^3 + C b ∧ F.Separable ∧ F.natDegree = 3*p ∧
    u.natDegree = p ∧ (∀ a : K, (u - C a).Separable) ∧ u ≠ X^p := by sorry
end OMA.S_mo_394425
